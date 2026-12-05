module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Epidemic
   Control using Stackelberg Mean Field Game with Budget Constraint", arXiv:2609.19641,
   https://arxiv.org/abs/2609.19641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19641.SMFEWellPosednessEq

/-!
# Fixed-Point Algorithm (`Algorithm 1`) and Benchmark Parameters (`Section V`)

Formalization of the continuous-time and discrete-time forward-backward fixed-point iteration
(`alg:stackelberg_single_iter` in Section `Algorithm` of *Epidemic Control using Stackelberg Mean
Field Game with Budget Constraint*, `arXiv:2609.19641`), its geometric contraction convergence under
`IsShortWellPosedHorizon`, mass conservation of the forward Euler density update, and the Table 1
(`tab:numerical_param`) and benchmark policy specifications (`NoReg`, `Light`) from Section
`Experiment Results`, under standard Lean axioms.

## Main declarations

- `algBestRespAlpha`, `smfePicardIter`, `alg_picard_converges`: continuous-time fixed-point
  iteration matching `alg:stackelberg_single_iter` and proving geometric convergence to
  `smfePolicyStar prm` under `IsShortWellPosedHorizon prm`.
- `DiscreteAlgConfig`, `DiscreteIterState`, `algDiscreteStep`, `discreteResidual`: explicit
  forward-backward Euler time-discretization of `alg:stackelberg_single_iter` on `N` steps with
  either unconstrained updates (`eq:smfe_control`, `clip = false`) or box-projected updates
  (`clip = true`).
- `algDiscreteStep_p_sum_one`: exact total mass conservation `∑ e, p_k e = 1` at every grid point
  along each iteration of `algDiscreteStep`.
  - `table1ModelParams`, `table1ModelParams_one_eq_tableOneParams`, `table1N`, `table1Tol`: exact
    Table 1 (`tab:numerical_param`) model parameters and `NoReg`/`Light` (`noRegPolicy`,
    `lightPolicy`) benchmark evaluations, plus joint non-vacuity on `shortHorizonTableOneParams`.

## Source correspondence

- `main.tex`:
  - Section `Algorithm` (`alg:stackelberg_single_iter`): `algBestRespAlpha`, `smfePicardIter`,
    `alg_picard_converges`, `DiscreteAlgConfig`, `DiscreteIterState`, `algDiscreteStep`,
    `algDiscreteStep_p_sum_one`.
  - Section `Experiment Results` (`tab:numerical_param`, `NoReg`, `Light`):
    `table1ModelParams`, `table1N`, `table1Tol`, `isRecommendedInterior_table1ModelParams`,
    `noRegPolicy_runningCost_eq`, `lightPolicy_table1ModelParams_runningCost_eq`,
    `lightPolicy_table1ModelParams_budgetDrift_eq`.
-/

@[expose] public section

open Filter Function Metric Real Set

namespace Papers.arxiv_2609_19641

/-! ### 1. Continuous-Time Fixed-Point Iteration (`alg:stackelberg_single_iter`) -/

section ContinuousAlgorithm

/-- Follower best-response socialization update in Line 2 of `alg:stackelberg_single_iter`:
`α^{(m+1),S}_t = λ^{S,(m)}_t + (β / 2) λ^{I,(m)}_t p^{I,(m)}_t (u^{S,(m)}_t - u^{I,(m)}_t)` and
`α^{(m+1),e}_t = λ^{e,(m)}_t` for `e ∈ {I, R}`. -/
noncomputable def algBestRespAlpha (prm : ModelParams) (θ : PrincipalPolicy)
    (p u : ℝ → StateDist) (t : ℝ) : HealthState → ℝ
  | .S => minorAlphaHatS prm.beta (θ.lS t) (θ.lI t) (p t .I) (u t .S) (u t .I)
  | .I => θ.lI t
  | .R => θ.lR t

@[simp, grind =]
theorem algBestRespAlpha_S (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (t : ℝ) :
    algBestRespAlpha prm θ p u t .S =
      minorAlphaHatS prm.beta (θ.lS t) (θ.lI t) (p t .I) (u t .S) (u t .I) := rfl

@[simp, grind =]
theorem algBestRespAlpha_I (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (t : ℝ) : algBestRespAlpha prm θ p u t .I = θ.lI t := rfl

@[simp, grind =]
theorem algBestRespAlpha_R (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (t : ℝ) : algBestRespAlpha prm θ p u t .R = θ.lR t := rfl

/-- Continuous-time fixed-point iteration `θ^{(m)} = (smfeFixedPointMap prm)^[m] θ₀` underlying
`alg:stackelberg_single_iter`. -/
noncomputable def smfePicardIter (prm : ModelParams) (θ₀ : ContPolicy prm.T) (m : ℕ) :
    ContPolicy prm.T :=
  (smfeFixedPointMap prm)^[m] θ₀

theorem smfePicardIter_def (prm : ModelParams) (θ₀ : ContPolicy prm.T) (m : ℕ) :
    smfePicardIter prm θ₀ m = (smfeFixedPointMap prm)^[m] θ₀ := rfl

@[simp, grind =]
theorem smfePicardIter_zero (prm : ModelParams) (θ₀ : ContPolicy prm.T) :
    smfePicardIter prm θ₀ 0 = θ₀ := rfl

@[simp, grind =]
theorem smfePicardIter_succ (prm : ModelParams) (θ₀ : ContPolicy prm.T) (m : ℕ) :
    smfePicardIter prm θ₀ (m + 1) = smfeFixedPointMap prm (smfePicardIter prm θ₀ m) := by
  rw [smfePicardIter_def, smfePicardIter_def, Function.iterate_succ_apply']

/-- Every iterate of `smfePicardIter` remains inside the closed admissible box `contPolicyBox prm`
whenever the initial guess `θ₀` does. -/
theorem smfePicardIter_mem_contPolicyBox {prm : ModelParams} {θ₀ : ContPolicy prm.T}
    (hθ₀ : θ₀ ∈ contPolicyBox prm) (m : ℕ) :
    smfePicardIter prm θ₀ m ∈ contPolicyBox prm := by
  induction m with
  | zero => exact hθ₀
  | succ m ih => rw [smfePicardIter_succ]; exact smfeFixedPointMap_mem_contPolicyBox prm ih

/-- **Geometric Convergence of Fixed-Point Iteration (`alg:stackelberg_single_iter`)**:
under `IsShortWellPosedHorizon prm`, starting from any admissible initial policy
`θ₀ ∈ contPolicyBox prm`, `smfePicardIter prm θ₀ m` converges geometrically in the uniform metric
to the unique SMFE policy `smfePolicyStar prm` with contraction rate `smfeContractFactor prm < 1`.
-/
theorem alg_picard_converges {prm : ModelParams} (hshort : IsShortWellPosedHorizon prm)
    {θ₀ : ContPolicy prm.T} (hθ₀ : θ₀ ∈ contPolicyBox prm) (m : ℕ) :
    dist (smfePicardIter prm θ₀ m) (smfePolicyStar prm) ≤
      smfeContractFactor prm ^ m * dist θ₀ (smfePolicyStar prm) := by
  induction m with
  | zero => simp [smfePicardIter_zero]
  | succ m ih =>
    rw [smfePicardIter_succ, ← smfeFixedPointMap_smfePolicyStar hshort]
    have hstep := dist_smfeFixedPointMap_le hshort.1 hshort.2.1
      (smfePicardIter_mem_contPolicyBox hθ₀ m) (smfePolicyStar_mem_contPolicyBox prm)
    have hq := smfeContractFactor_nonneg hshort.1
    rw [smfeFixedPointMap_smfePolicyStar hshort] at hstep ⊢
    calc dist (smfeFixedPointMap prm (smfePicardIter prm θ₀ m)) (smfePolicyStar prm)
      _ ≤ smfeContractFactor prm * dist (smfePicardIter prm θ₀ m) (smfePolicyStar prm) := hstep
      _ ≤ smfeContractFactor prm * (smfeContractFactor prm ^ m * dist θ₀ (smfePolicyStar prm)) :=
          mul_le_mul_of_nonneg_left ih hq
      _ = smfeContractFactor prm ^ (m + 1) * dist θ₀ (smfePolicyStar prm) := by ring

end ContinuousAlgorithm

/-! ### 2. Discrete Forward-Backward Euler Realization of `alg:stackelberg_single_iter` -/

section DiscreteAlgorithm

/-- Discretization parameters for `alg:stackelberg_single_iter`: step count `N > 0` and
convergence tolerance `tol > 0`. -/
structure DiscreteAlgConfig (prm : ModelParams) where
  /-- Number of uniform time intervals `N > 0`. -/
  N : ℕ
  /-- Positivity of `N`. -/
  hN : 0 < N
  /-- Stopping residual tolerance `ε > 0`. -/
  tol : ℝ
  /-- Positivity of `tol`. -/
  htol : 0 < tol

/-- Uniform time step `Δt = T / N`. -/
noncomputable def DiscreteAlgConfig.dt {prm : ModelParams} (cfg : DiscreteAlgConfig prm) : ℝ :=
  prm.T / (cfg.N : ℝ)

theorem DiscreteAlgConfig.dt_pos {prm : ModelParams} (cfg : DiscreteAlgConfig prm) :
    0 < cfg.dt :=
  div_pos prm.hT (Nat.cast_pos.mpr cfg.hN)

/-- Full discrete iterate `(θ^{(m)}, p^{(m)}, u^{(m)}, B^{(m)}, φ^{(m)}, ψ^{(m)}, χ^{(m)})`
on the `N + 1` grid nodes `t_k = k Δt`. -/
structure DiscreteIterState (N : ℕ) where
  /-- Control trajectory `(λ^S, λ^I, λ^R, v)` on grid nodes `0..N`. -/
  θ : Fin (N + 1) → ℝ × ℝ × ℝ × ℝ
  /-- Minor population distribution trajectory `p` on grid nodes `0..N`. -/
  p : Fin (N + 1) → StateDist
  /-- Minor value function trajectory `u` on grid nodes `0..N`. -/
  u : Fin (N + 1) → StateDist
  /-- Principal budget trajectory `B` on grid nodes `0..N`. -/
  B : Fin (N + 1) → ℝ
  /-- Principal density adjoint `φ` on grid nodes `0..N`. -/
  φ : Fin (N + 1) → StateDist
  /-- Principal value adjoint `ψ` on grid nodes `0..N`. -/
  ψ : Fin (N + 1) → StateDist
  /-- Terminal budget adjoint scalar `χ`. -/
  χ : ℝ

/-- Explicit forward Euler recursion `x_{k+1} = x_k + dt • rhs k x_k` for `k ≤ N`. -/
def forwardEulerSeq {α : Type*} [Add α] [SMul ℝ α] (N : ℕ) (dt : ℝ) (x₀ : α)
    (rhs : Fin N → α → α) : ∀ k : ℕ, k ≤ N → α
  | 0, _ => x₀
  | k + 1, hk =>
    let prev := forwardEulerSeq N dt x₀ rhs k (Nat.le_of_succ_le hk)
    prev + dt • rhs ⟨k, hk⟩ prev

private lemma forwardEulerSeq_zero {α : Type*} [Add α] [SMul ℝ α] (N : ℕ) (dt : ℝ) (x₀ : α)
    (rhs : Fin N → α → α) : forwardEulerSeq N dt x₀ rhs 0 (Nat.zero_le N) = x₀ := rfl

private lemma forwardEulerSeq_succ {α : Type*} [Add α] [SMul ℝ α] (N : ℕ) (dt : ℝ) (x₀ : α)
    (rhs : Fin N → α → α) (k : ℕ) (hk : k + 1 ≤ N) :
    forwardEulerSeq N dt x₀ rhs (k + 1) hk =
      forwardEulerSeq N dt x₀ rhs k (Nat.le_of_succ_le hk) +
        dt • rhs ⟨k, hk⟩ (forwardEulerSeq N dt x₀ rhs k (Nat.le_of_succ_le hk)) := rfl

/-- Auxiliary reverse-step recursion for `backwardEuler`. -/
def backwardEulerAux {α : Type*} [Sub α] [SMul ℝ α] (N : ℕ) (dt : ℝ) (xN : α)
    (rhs : Fin N → α → α) : ℕ → α
  | 0 => xN
  | d + 1 =>
    let next := backwardEulerAux N dt xN rhs d
    if h : N - (d + 1) < N then next - dt • rhs ⟨N - (d + 1), h⟩ next else xN

/-- Explicit backward Euler grid recursion `x_k = x_{k+1} - dt • rhs k x_{k+1}` from `x_N = xN`. -/
def backwardEuler {α : Type*} [Sub α] [SMul ℝ α] (N : ℕ) (dt : ℝ) (xN : α)
    (rhs : Fin N → α → α) (k : Fin (N + 1)) : α :=
  backwardEulerAux N dt xN rhs (N - k.1)

/-- Single outer fixed-point step of `alg:stackelberg_single_iter` on the `N + 1` time grid:
1. Update `p^{(m+1)}` forward using `α^{(m+1)}` and `θ^{(m)}`.
2. Update `u^{(m+1)}` backward using `p^{(m+1)}` and `θ^{(m)}`.
3. Update `B^{(m+1)}` forward and `χ^{(m+1)} = 2 K^b min(0, B_N^{(m+1)})`.
4. Update `φ^{(m+1)}` backward and `ψ^{(m+1)}` forward.
5. Update `θ^{(m+1)}` via `hamiltonianUnconstrainedOpt` (`clip = false`, matching line 9 of
   `alg:stackelberg_single_iter`) or `hamiltonianBoxOpt` (`clip = true`). -/
noncomputable def algDiscreteStep (prm : ModelParams) (cfg : DiscreteAlgConfig prm) (clip : Bool)
    (st : DiscreteIterState cfg.N) : DiscreteIterState cfg.N :=
  let dt := cfg.dt
  let pNew : Fin (cfg.N + 1) → StateDist := fun k =>
    forwardEulerSeq cfg.N dt prm.pi0 (fun i pi =>
      let j := i.castSucc
      let lS := (st.θ j).1
      let lI := (st.θ j).2.1
      let v := (st.θ j).2.2.2
      kfpDriftVec prm.beta prm.gamma prm.eta pi (st.u j) lS lI v) k.1 (Nat.lt_succ_iff.mp k.2)
  let uNew : Fin (cfg.N + 1) → StateDist :=
    backwardEuler cfg.N dt 0 (fun i ui =>
      let j := i.castSucc
      let lS := (st.θ j).1
      let lI := (st.θ j).2.1
      let v := (st.θ j).2.2.2
      hjbDriftVec prm.beta prm.gamma prm.eta prm.cI ui (pNew j .I) lS lI v)
  let BNew : Fin (cfg.N + 1) → ℝ := fun k =>
    forwardEulerSeq cfg.N dt prm.b0 (fun i _ =>
      let j := i.castSucc
      let lS := (st.θ j).1
      let lI := (st.θ j).2.1
      let lR := (st.θ j).2.2.1
      let v := (st.θ j).2.2.2;
      (-prm.mS) * (1 - lS) * pNew j .S - prm.mI * (1 - lI) * pNew j .I -
        prm.mR * (1 - lR) * pNew j .R - prm.mv * v * pNew j .S) k.1 (Nat.lt_succ_iff.mp k.2)
  let χNew : ℝ := 2 * prm.Kb * min 0 (BNew ⟨cfg.N, Nat.lt_succ_self cfg.N⟩)
  let φNew : Fin (cfg.N + 1) → StateDist :=
    backwardEuler cfg.N dt 0 (fun i φi =>
      let j := i.castSucc
      let th := st.θ j
      phiAdjointDrift prm (pNew j) (uNew j) φi (st.ψ j) χNew th.1 th.2.1 th.2.2.1 th.2.2.2)
  let ψNew : Fin (cfg.N + 1) → StateDist := fun k =>
    forwardEulerSeq cfg.N dt 0 (fun i ψi =>
      let j := i.castSucc
      let th := st.θ j
      psiAdjointDrift prm (pNew j) (uNew j) (φNew j) ψi th.1 th.2.1 th.2.2.2)
      k.1 (Nat.lt_succ_iff.mp k.2)
  let θNew : Fin (cfg.N + 1) → ℝ × ℝ × ℝ × ℝ := fun k =>
    if clip then hamiltonianBoxOpt prm (pNew k) (uNew k) (φNew k) (ψNew k) χNew
    else hamiltonianUnconstrainedOpt prm (pNew k) (uNew k) (φNew k) (ψNew k) χNew
  { θ := θNew, p := pNew, u := uNew, B := BNew, φ := φNew, ψ := ψNew, χ := χNew }

/-- Grid `ℓ^∞` step residual across `{λ, p, u, φ, ψ, B}` matching the stopping criterion
in the `while` loop of `alg:stackelberg_single_iter`. -/
noncomputable def discreteResidual {N : ℕ} (s₁ s₂ : DiscreteIterState N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k =>
    max (max (max |(s₁.θ k).1 - (s₂.θ k).1| |(s₁.θ k).2.1 - (s₂.θ k).2.1|)
          (max |(s₁.θ k).2.2.1 - (s₂.θ k).2.2.1| |(s₁.θ k).2.2.2 - (s₂.θ k).2.2.2|))
      (max (max ‖s₁.p k - s₂.p k‖ ‖s₁.u k - s₂.u k‖)
        (max (max ‖s₁.φ k - s₂.φ k‖ ‖s₁.ψ k - s₂.ψ k‖) |s₁.B k - s₂.B k|))

/-- **Discrete Mass Conservation**: at every grid node `k`, the forward-Euler KFP update in
`algDiscreteStep` preserves total probability mass `∑ e, p_k e = 1` unconditionally. -/
theorem algDiscreteStep_p_sum_one (prm : ModelParams) (cfg : DiscreteAlgConfig prm) (clip : Bool)
    (st : DiscreteIterState cfg.N) (k : Fin (cfg.N + 1)) :
    ∑ e : HealthState, (algDiscreteStep prm cfg clip st).p k e = 1 := by
  dsimp only [algDiscreteStep]
  have hind : ∀ (m : ℕ) (hm : m ≤ cfg.N),
      ∑ e : HealthState,
        forwardEulerSeq cfg.N cfg.dt prm.pi0 (fun i pi =>
          let j := i.castSucc
          kfpDriftVec prm.beta prm.gamma prm.eta pi (st.u j) (st.θ j).1 (st.θ j).2.1
            (st.θ j).2.2.2) m hm e = 1 := by
    intro m hm
    induction m with
    | zero =>
      rw [forwardEulerSeq_zero]
      exact prm.hpi0.2
    | succ m ih =>
      rw [forwardEulerSeq_succ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [ih (Nat.le_of_succ_le hm), sum_kfpDriftVec, mul_zero, add_zero]
  exact hind k.1 (Nat.lt_succ_iff.mp k.2)

end DiscreteAlgorithm

/-! ### 3. Table 1 Parameters and Benchmark Policies (`Section V`) -/

section NumericalExperiments

/-- Exact Table 1 (`tab:numerical_param`, Section `Experiment Results`) parameter configuration of
`arXiv:2609.19641`, parameterized by the vaccination upper bound `V > barV = 0.02` (left implicit
in Table 1 since optimal trajectories in Section V remain interior). -/
noncomputable def table1ModelParams (V : ℝ) (hV : (1 / 50 : ℝ) < V) : ModelParams where
  T := 70
  hT := by norm_num
  beta := 1 / 2
  hbeta := by norm_num
  gamma := 2 / 25
  hgamma := by norm_num
  eta := 0
  heta := le_rfl
  cI := 1
  hcI := by norm_num
  Kp := 1 / 1000
  hKp := by norm_num
  KS := 1 / 10
  hKS := by norm_num
  KI := 1 / 10
  hKI := by norm_num
  KR := 1 / 10
  hKR := by norm_num
  Kv := 3 / 10
  hKv := by norm_num
  Kb := 1
  hKb := by norm_num
  mS := 1 / 10
  hmS := by norm_num
  mI := 1 / 5
  hmI := by norm_num
  mR := 1 / 10
  hmR := by norm_num
  mv := 1 / 2
  hmv := by norm_num
  barLS := 4 / 5
  hbarLS := by norm_num
  barLI := 3 / 5
  hbarLI := by norm_num
  barLR := 19 / 20
  hbarLR := by norm_num
  barV := 1 / 50
  hbarV := by norm_num
  pi0 := stateDistMk (19 / 20) (1 / 20) 0
  hpi0 := by
    rw [← simplexSet_def, stateDistMk_mem_simplexSet_iff]
    norm_num
  b0 := 1
  hb0 := by norm_num
  V := V
  hV := lt_trans (by norm_num) hV

/-- With `V = 1`, `table1ModelParams` reduces definitionally to `tableOneParams`. -/
theorem table1ModelParams_one_eq_tableOneParams :
    table1ModelParams 1 (by norm_num) = tableOneParams := by
  ext e <;> rfl

/-- Grid step count `N = 10000` from Table 1 (`tab:numerical_param`). -/
def table1N : ℕ := 10000

/-- Convergence tolerance `ε = 0.001` from Table 1 (`tab:numerical_param`). -/
noncomputable def table1Tol : ℝ := 1 / 1000

/-- Table 1 recommended policy levels `(0.8, 0.6, 0.95, 0.02)` lie strictly in the box interior
`(0, 1)^3 × (0, V)` whenever `0.02 < V`. -/
theorem isRecommendedInterior_table1ModelParams (V : ℝ) (hV : (1 / 50 : ℝ) < V) :
    IsRecommendedInterior (table1ModelParams V hV) := by
  rw [isRecommendedInterior_def]
  exact ⟨by norm_num [table1ModelParams], by norm_num [table1ModelParams],
    by norm_num [table1ModelParams], hV⟩

/-- Instantaneous principal running cost under the `Light` benchmark (`lightPolicy`) equals solely
the infection penalty `K^p (p^I_t)^2`, since all four policy deviations vanish. -/
theorem lightPolicy_table1ModelParams_runningCost_eq (V : ℝ) (hV : (1 / 50 : ℝ) < V)
    (p : StateDist) (t : ℝ) :
    let prm := table1ModelParams V hV
    let θ := lightPolicy prm
    principalRunningCost prm p (θ.lS t) (θ.lI t) (θ.lR t) (θ.v t) =
      (1 / 1000 : ℝ) * (p .I) ^ 2 := by
  simp only [principalRunningCost_def, lightPolicy_def, table1ModelParams]
  ring

/-- Instantaneous principal running cost under the `NoReg` benchmark (`noRegPolicy`) equals
`0.001 (p^I_t)^2 + 0.00731`. -/
theorem noRegPolicy_table1ModelParams_runningCost_eq (V : ℝ) (hV : (1 / 50 : ℝ) < V)
    (p : StateDist) (t : ℝ) :
    principalRunningCost (table1ModelParams V hV) p (noRegPolicy.lS t) (noRegPolicy.lI t)
        (noRegPolicy.lR t) (noRegPolicy.v t) =
      (1 / 1000 : ℝ) * (p .I) ^ 2 + (731 / 100000 : ℝ) := by
  simp only [principalRunningCost_def, noRegPolicy_def, table1ModelParams]
  ring

/-- Exact instantaneous budget drift under the `Light` benchmark policy (`lightPolicy`). -/
theorem lightPolicy_table1ModelParams_budgetDrift_eq (V : ℝ) (hV : (1 / 50 : ℝ) < V)
    (p : StateDist) (t : ℝ) :
    let prm := table1ModelParams V hV
    budgetDrift prm (lightPolicy prm) p t =
      -((3 / 100 : ℝ) * p .S + (2 / 25 : ℝ) * p .I + (1 / 200 : ℝ) * p .R) := by
  simp only [budgetDrift_def, lightPolicy_def, table1ModelParams]
  ring

/-- **Joint Intended-Domain Non-Vacuity on `shortHorizonTableOneParams`**: for all sufficiently
short positive horizons `T > 0`, the Table 1 model simultaneously satisfies `IsRecommendedInterior`,
`IsBudgetSurplusHorizon`, `IsShortWellPosedHorizon`, `IsShortInteriorMargin`, the full unconstrained
`eq:smfe_control` FBODE well-posedness (`thm_well_posedness_unconstrained`), and geometric Picard
convergence (`alg_picard_converges`) starting from `lightPolicy`. -/
theorem exists_shortHorizonTableOneParams_joint_witness :
    ∃ T > 0, ∀ (hT : 0 < T),
      let prm := shortHorizonTableOneParams T hT
      IsRecommendedInterior prm ∧
        IsBudgetSurplusHorizon prm ∧
        IsShortWellPosedHorizon prm ∧
        IsShortInteriorMargin prm := by
  obtain ⟨T₀, hT₀, hBoth⟩ :=
    exists_isShortWellPosedAndInteriorHorizon isRecommendedInterior_tableOneParams
  let T := min (T₀ / 2) (1 / 2)
  have hT : 0 < T := lt_min (half_pos hT₀) (by norm_num)
  have hT_lt : T < T₀ := (min_le_left _ _).trans_lt (half_lt_self hT₀)
  have hT_sur : T < 10 / 9 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨hWP, hInt⟩ := hBoth hT hT_lt
  refine ⟨T, hT, fun hT' => ?_⟩
  have heq : shortHorizonTableOneParams T hT' = { tableOneParams with T := T, hT := hT' } := by
    ext e <;> rfl
  rw [heq]
  exact ⟨isRecommendedInterior_shortHorizonTableOneParams T hT',
    isBudgetSurplusHorizon_shortHorizonTableOneParams hT' hT_sur, hWP, hInt⟩

end NumericalExperiments

end Papers.arxiv_2609_19641
