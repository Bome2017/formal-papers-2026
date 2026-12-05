module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13169.FlowMapGuarantees

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Numerical Experiment Benchmark MFGs: Cybersecurity Erratum and Quadratic Family

Formalization in Lean with standard axioms of the two benchmark mean-field game models in
Section 5 and Appendix G of
`arXiv:2602.13169v1`:

1. **Low-dimensional cybersecurity model**: explicit 4-state space `{DS, DI, US, UI}` (`Fin 4`),
   running cost `csRunningCost`, terminal cost `csTerminalCost`, `csMFG` / `csFamily`, and
   binary-action Hamiltonian `csBinaryHamiltonian`. Because the stated running cost is independent
   of the transition rate vector `a` (and binary bang-bang control switches linearly between two
   rate matrices `q₀, q₁`), the example fails `IsRegularMFG` / `IsParametricRegular` (Assumption
   2.1/2.2, contradicting the claim in Section 2.2 that all Section 5 test cases satisfy the
   standing assumptions): there is no unique minimizer at `p = 0`, the Hamiltonian is not
   differentiable at `p = 0`, and its second derivative vanishes along every nonzero ray where it
   is twice differentiable (and vanishes identically off the switching hyperplane for the binary
   control Hamiltonian).
2. **High-dimensional quadratic model**: arbitrary-dimension `quadraticFamily d` with `T = 1`,
   `rateSet = [1, 3]`, `f(x, a) = 4 ∑_{y ≠ x} (a_y - 2)^2`, `F(x, η) = η_x`, `K = [0, 1]^d`, and
   `g_κ(x, η) = κ_x + η_x`. Proves `IsParametricRegular (quadraticFamily d)` for every
   `[NeZero d]` with dimension-free bounds (`r₀ = 2`, `oscBoundAt 2 ≤ 3`, `W = 3 < W' = 7`,
   `C2H = 1 / 16`, `L_H2 = 0`, `L_F = 0`, `L_g = 0`, `C_κ = 1`), instantiates the paper's
   benchmark dimensions `d = 3, 4, 5, 10, 20`, and proves `quadraticFamily_joint_nonvacuity`
   combining joint Lipschitz continuity, ReLU approximation, and sample complexity on concrete
   non-vacuous domain and measure witnesses.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Real Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_13169

/-! ## 1. Example 1: Low-Dimensional Cybersecurity Model and Regularity Erratum -/

/-- Defended susceptible state `DS` in the 4-state cybersecurity model (`Fin 4`). -/
@[expose] def csDS : Fin 4 := 0

/-- Defended infected state `DI` in the 4-state cybersecurity model (`Fin 4`). -/
@[expose] def csDI : Fin 4 := 1

/-- Undefended susceptible state `US` in the 4-state cybersecurity model (`Fin 4`). -/
@[expose] def csUS : Fin 4 := 2

/-- Undefended infected state `UI` in the 4-state cybersecurity model (`Fin 4`). -/
@[expose] def csUI : Fin 4 := 3

theorem csDS_def : csDS = 0 := rfl
theorem csDI_def : csDI = 1 := rfl
theorem csUS_def : csUS = 2 := rfl
theorem csUI_def : csUI = 3 := rfl

/-- Running cost `f(x, a) = k_D 1_{DS, DI}(x) + k_I 1_{DI, UI}(x)` of the cybersecurity model. -/
@[expose] def csRunningCost (k_D k_I : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ :=
  fun x _ ↦ (if x = csDS ∨ x = csDI then k_D else 0) +
    (if x = csDI ∨ x = csUI then k_I else 0)

theorem csRunningCost_def (k_D k_I : ℝ) :
    csRunningCost k_D k_I = fun x _ ↦
      (if x = csDS ∨ x = csDI then k_D else 0) +
        (if x = csDI ∨ x = csUI then k_I else 0) := rfl

@[simp, grind =] theorem csRunningCost_apply (k_D k_I : ℝ) (x : Fin 4)
    (a : EuclideanSpace ℝ (Fin 4)) :
    csRunningCost k_D k_I x a =
      (if x = csDS ∨ x = csDI then k_D else 0) +
        (if x = csDI ∨ x = csUI then k_I else 0) := rfl

/-- Parametrized terminal cost `g_κ(x, η) = κ_0 1_{DI, UI}(x)` of the cybersecurity model. -/
@[expose] def csTerminalCost (κ : EuclideanSpace ℝ (Fin 1)) :
    Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ :=
  fun x _ ↦ if x = csDI ∨ x = csUI then κ.ofLp 0 else 0

theorem csTerminalCost_def (κ : EuclideanSpace ℝ (Fin 1)) :
    csTerminalCost κ = fun x _ ↦ if x = csDI ∨ x = csUI then κ.ofLp 0 else 0 := rfl

@[simp, grind =] theorem csTerminalCost_apply (κ : EuclideanSpace ℝ (Fin 1)) (x : Fin 4)
    (η : EuclideanSpace ℝ (Fin 4)) :
    csTerminalCost κ x η = if x = csDI ∨ x = csUI then κ.ofLp 0 else 0 := rfl

/-- Finite-state MFG instance corresponding to the stated cybersecurity model at parameter `κ`. -/
@[expose] def csMFG (T k_D k_I : ℝ) (rateSet : Set ℝ)
    (γ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (κ : EuclideanSpace ℝ (Fin 1)) : FiniteStateMFG 4 where
  horizon := T
  rateSet := rateSet
  runningActionCost := csRunningCost k_D k_I
  runningMeanFieldCost := fun _ _ ↦ 0
  terminalCost := csTerminalCost κ
  rateSelector := γ

@[simp, grind =] theorem csMFG_horizon (T k_D k_I : ℝ) (rateSet : Set ℝ)
    (γ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (κ : EuclideanSpace ℝ (Fin 1)) : (csMFG T k_D k_I rateSet γ κ).horizon = T := rfl

@[simp, grind =] theorem csMFG_rateSet (T k_D k_I : ℝ) (rateSet : Set ℝ)
    (γ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (κ : EuclideanSpace ℝ (Fin 1)) : (csMFG T k_D k_I rateSet γ κ).rateSet = rateSet := rfl

@[simp, grind =] theorem csMFG_runningActionCost (T k_D k_I : ℝ) (rateSet : Set ℝ)
    (γ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (κ : EuclideanSpace ℝ (Fin 1)) :
    (csMFG T k_D k_I rateSet γ κ).runningActionCost = csRunningCost k_D k_I := rfl

@[simp, grind =] theorem csMFG_runningMeanFieldCost (T k_D k_I : ℝ) (rateSet : Set ℝ)
    (γ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (κ : EuclideanSpace ℝ (Fin 1)) :
    (csMFG T k_D k_I rateSet γ κ).runningMeanFieldCost = fun _ _ ↦ 0 := rfl

@[simp, grind =] theorem csMFG_terminalCost (T k_D k_I : ℝ) (rateSet : Set ℝ)
    (γ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (κ : EuclideanSpace ℝ (Fin 1)) :
    (csMFG T k_D k_I rateSet γ κ).terminalCost = csTerminalCost κ := rfl

@[simp, grind =] theorem csMFG_rateSelector (T k_D k_I : ℝ) (rateSet : Set ℝ)
    (γ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (κ : EuclideanSpace ℝ (Fin 1)) : (csMFG T k_D k_I rateSet γ κ).rateSelector = γ := rfl

/-- Parametrized MFG family for the cybersecurity model with `κ ∈ [0, 10]`. -/
@[expose] def csFamily (T k_D k_I : ℝ) (rateSet : Set ℝ)
    (γ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) :
    ParametricMFGFamily 4 1 where
  horizon := T
  rateSet := rateSet
  runningActionCost := csRunningCost k_D k_I
  runningMeanFieldCost := fun _ _ ↦ 0
  paramSet := {κ : EuclideanSpace ℝ (Fin 1) | κ.ofLp 0 ∈ Icc 0 10}
  paramTerminalCost := csTerminalCost
  rateSelector := γ

@[simp, grind =] theorem csFamily_paramSet (T k_D k_I : ℝ) (rateSet : Set ℝ)
    (γ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) :
    (csFamily T k_D k_I rateSet γ).paramSet =
      {κ : EuclideanSpace ℝ (Fin 1) | κ.ofLp 0 ∈ Icc 0 10} := rfl

@[simp, grind =] theorem csFamily_toMFG (T k_D k_I : ℝ) (rateSet : Set ℝ)
    (γ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (κ : EuclideanSpace ℝ (Fin 1)) :
    (csFamily T k_D k_I rateSet γ).toMFG κ = csMFG T k_D k_I rateSet γ κ := rfl

/-- Two-action binary control Hamiltonian `min (f x + ⟪q₀ x, p⟫) (f x + ⟪q₁ x, p⟫)` for a
bang-bang transition between rate rows `q₀` and `q₁`. -/
@[expose] def csBinaryHamiltonian (f : Fin 4 → ℝ) (q₀ q₁ : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (x : Fin 4) (p : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  min (f x + ⟪q₀ x, p⟫) (f x + ⟪q₁ x, p⟫)

theorem csBinaryHamiltonian_def (f : Fin 4 → ℝ) (q₀ q₁ : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (x : Fin 4) (p : EuclideanSpace ℝ (Fin 4)) :
    csBinaryHamiltonian f q₀ q₁ x p = min (f x + ⟪q₀ x, p⟫) (f x + ⟪q₁ x, p⟫) := rfl

@[simp, grind =] theorem csBinaryHamiltonian_apply (f : Fin 4 → ℝ)
    (q₀ q₁ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (x : Fin 4) (p : EuclideanSpace ℝ (Fin 4)) :
    csBinaryHamiltonian f q₀ q₁ x p = min (f x + ⟪q₀ x, p⟫) (f x + ⟪q₁ x, p⟫) := rfl

private theorem exists_ne_of_two_le {d : ℕ} (hd : 2 ≤ d) (x : Fin d) : ∃ y : Fin d, y ≠ x := by
  by_cases hx : x.val = 0
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩; have h1 : (1 : ℕ) = x.val := congrArg Fin.val h; omega
  · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩; have h1 : (0 : ℕ) = x.val := congrArg Fin.val h; omega

/-- If `d ≥ 2`, `M.rateSet` has two distinct rates, and `M.runningActionCost x` is constant on
`AdmissibleRateVec M.rateSet x`, then no selector `γ` can have a unique minimizer at `p = 0`. -/
theorem nonunique_minimizer_at_zero_of_action_independent {d : ℕ} (hd : 2 ≤ d)
    (M : FiniteStateMFG d) (x : Fin d) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ M.rateSet)
    (hr₂ : r₂ ∈ M.rateSet) (hne : r₁ ≠ r₂)
    (hf_const : ∀ a ∈ AdmissibleRateVec M.rateSet x,
      ∀ b ∈ AdmissibleRateVec M.rateSet x, M.runningActionCost x a = M.runningActionCost x b)
    (γ : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ¬ IsOptimalRateSelector M.rateSet M.runningActionCost γ x 0 := by
  intro hγ
  obtain ⟨y, hyx⟩ := exists_ne_of_two_le hd x
  have ha₁ : constRateVec x r₁ ∈ AdmissibleRateVec M.rateSet x :=
    constRateVec_mem_admissibleRateVec x hr₁
  have ha₂ : constRateVec x r₂ ∈ AdmissibleRateVec M.rateSet x :=
    constRateVec_mem_admissibleRateVec x hr₂
  have h12 : constRateVec x r₁ ≠ constRateVec x r₂ := fun heq ↦ by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp y) heq
    rw [constRateVec_ofLp, ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim), constRateVec_ofLp,
      ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim)] at hcoord
    exact hne hcoord
  by_cases hq : constRateVec x r₁ = γ x 0
  · have hne2 : constRateVec x r₂ ≠ γ x 0 := fun h ↦ h12 (hq.trans h.symm)
    have hlt := hγ.2 (constRateVec x r₂) ha₂ hne2
    simp only [inner_zero_right, add_zero] at hlt
    exact (hf_const _ hγ.1 _ ha₂).not_lt hlt
  · have hlt := hγ.2 (constRateVec x r₁) ha₁ hq
    simp only [inner_zero_right, add_zero] at hlt
    exact (hf_const _ hγ.1 _ ha₁).not_lt hlt

/-- Any `FiniteStateMFG d` (`2 ≤ d`) with two distinct admissible rates and an action-independent
running cost at some state fails `IsRegularMFG`. -/
theorem not_isRegularMFG_of_action_independent {d : ℕ} (hd : 2 ≤ d)
    (M : FiniteStateMFG d) (x : Fin d) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ M.rateSet)
    (hr₂ : r₂ ∈ M.rateSet) (hne : r₁ ≠ r₂)
    (hf_const : ∀ a ∈ AdmissibleRateVec M.rateSet x,
      ∀ b ∈ AdmissibleRateVec M.rateSet x, M.runningActionCost x a = M.runningActionCost x b) :
    ¬ IsRegularMFG M :=
  fun hreg ↦ nonunique_minimizer_at_zero_of_action_independent hd M x hr₁ hr₂ hne hf_const
    M.rateSelector (hreg.2.2.2.2.2.1 x 0)

/-- When `M.rateSet` is compact with two distinct rates and `M.runningActionCost x` is constant on
`AdmissibleRateVec M.rateSet x`, `M.hamiltonian x` is not differentiable at `0`. -/
theorem not_differentiableAt_zero_hamiltonian_of_action_independent {d : ℕ} (hd : 2 ≤ d)
    (M : FiniteStateMFG d) (hA_comp : IsCompact M.rateSet) (x : Fin d)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ M.rateSet) (hr₂ : r₂ ∈ M.rateSet) (hne : r₁ ≠ r₂)
    {c : ℝ} (hf_const : ∀ a ∈ AdmissibleRateVec M.rateSet x, M.runningActionCost x a = c) :
    ¬ DifferentiableAt ℝ (M.hamiltonian x) 0 := by
  intro hdiff
  obtain ⟨y, hyx⟩ := exists_ne_of_two_le hd x
  let e_y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun z : Fin d ↦ if z = y then (1 : ℝ) else 0)
  have hf_cont : ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x) :=
    (continuousOn_const (c := c)).congr fun a ha ↦ hf_const a ha
  have hH0 : M.hamiltonian x 0 = c := by
    have hA_ne : M.rateSet.Nonempty := ⟨r₁, hr₁⟩
    obtain ⟨a, ha_mem, ha_eq, _⟩ :=
      M.exists_mem_admissibleRateVec_hamiltonian_eq hA_ne hA_comp x hf_cont 0
    simpa [hf_const a ha_mem] using ha_eq.symm
  have hline : HasDerivAt (fun t : ℝ ↦ M.hamiltonian x (t • e_y))
      (fderiv ℝ (M.hamiltonian x) 0 e_y) 0 := by
    have harg : HasDerivAt (fun t : ℝ ↦ t • e_y) e_y 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const e_y
    have hfd : HasFDerivAt (M.hamiltonian x) (fderiv ℝ (M.hamiltonian x) 0) ((0 : ℝ) • e_y) := by
      simpa using hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 harg
  let r_lo : ℝ := min r₁ r₂
  let r_hi : ℝ := max r₁ r₂
  have hr_lo_mem : r_lo ∈ M.rateSet := min_rec' (· ∈ M.rateSet) hr₁ hr₂
  have hr_hi_mem : r_hi ∈ M.rateSet := max_rec' (· ∈ M.rateSet) hr₁ hr₂
  have hr_lt : r_lo < r_hi := min_lt_max.mpr hne
  have hpos_slope : ∀ᶠ t : ℝ in 𝓝[>] 0, (M.hamiltonian x (t • e_y) - c) / t ≤ r_lo := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ha_mem := constRateVec_mem_admissibleRateVec x hr_lo_mem
    have hle := M.hamiltonian_le hA_comp x hf_cont (t • e_y) ha_mem
    have hsum : ∑ z ∈ Finset.univ.erase x, (constRateVec x r_lo).ofLp z * (t • e_y).ofLp z =
        r_lo * t := by
      rw [Finset.sum_eq_single y]
      · rw [constRateVec_ofLp, ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim), PiLp.smul_apply,
          smul_eq_mul]
        dsimp only [e_y]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one, mul_comm]
      · intro z _ hzy; simp [e_y, hzy]
      · intro hy_not; exact absurd (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩) hy_not
    rw [hf_const _ ha_mem, hsum] at hle
    exact (div_le_iff₀ ht).mpr (by linarith)
  have hneg_slope : ∀ᶠ t : ℝ in 𝓝[<] 0, r_hi ≤ (M.hamiltonian x (t • e_y) - c) / t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    have ha_mem := constRateVec_mem_admissibleRateVec x hr_hi_mem
    have hle := M.hamiltonian_le hA_comp x hf_cont (t • e_y) ha_mem
    have hsum : ∑ z ∈ Finset.univ.erase x, (constRateVec x r_hi).ofLp z * (t • e_y).ofLp z =
        r_hi * t := by
      rw [Finset.sum_eq_single y]
      · rw [constRateVec_ofLp, ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim), PiLp.smul_apply,
          smul_eq_mul]
        dsimp only [e_y]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one, mul_comm]
      · intro z _ hzy; simp [e_y, hzy]
      · intro hy_not; exact absurd (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩) hy_not
    rw [hf_const _ ha_mem, hsum] at hle
    exact (le_div_iff_of_neg ht).mpr (by linarith)
  have htr : Tendsto (fun t : ℝ ↦ (M.hamiltonian x (t • e_y) - c) / t)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (M.hamiltonian x) 0 e_y)) := by
    simpa [hH0, div_eq_inv_mul] using hline.tendsto_slope_zero_right
  have htl : Tendsto (fun t : ℝ ↦ (M.hamiltonian x (t • e_y) - c) / t)
      (𝓝[<] 0) (𝓝 (fderiv ℝ (M.hamiltonian x) 0 e_y)) := by
    simpa [hH0, div_eq_inv_mul] using hline.tendsto_slope_zero_left
  have h1 := le_of_tendsto htr hpos_slope
  have h2 := ge_of_tendsto htl hneg_slope
  linarith

/-- Positive homogeneity of `M.hamiltonian x · - c` along nonnegative rays when
`M.runningActionCost x` equals a constant `c` on `AdmissibleRateVec M.rateSet x`. -/
theorem hamiltonian_smul_eq_of_action_independent {d : ℕ} (M : FiniteStateMFG d)
    (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet) (x : Fin d)
    {c : ℝ} (hf_const : ∀ a ∈ AdmissibleRateVec M.rateSet x, M.runningActionCost x a = c)
    (p : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    M.hamiltonian x (t • p) - c = t * (M.hamiltonian x p - c) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun a ↦ ∑ y ∈ Finset.univ.erase x, a.ofLp y * p.ofLp y
  let S : Set ℝ := g '' AdmissibleRateVec M.rateSet x
  have hK : IsCompact (AdmissibleRateVec M.rateSet x) := isCompact_admissibleRateVec hA_comp x
  have hg_cont : Continuous g := by
    have hproj (y : Fin d) : Continuous (fun a : EuclideanSpace ℝ (Fin d) ↦ a.ofLp y) :=
      (EuclideanSpace.proj y).continuous
    fun_prop
  have hS_ne : S.Nonempty := (admissibleRateVec_nonempty hA_ne x).image g
  have hS_bdd : BddBelow S := (hK.image hg_cont).bddBelow
  have hH_eq : ∀ q : ℝ, M.hamiltonian x (q • p) = sInf ((fun s : ℝ ↦ c + q * s) '' S) := by
    intro q; rw [FiniteStateMFG.hamiltonian_def]; congr 1; ext v; constructor
    · rintro ⟨a, ha, rfl⟩; refine ⟨g a, ⟨a, ha, rfl⟩, ?_⟩
      dsimp only; rw [hf_const a ha]; dsimp only [g]; rw [Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun y _ ↦ by simp; ring
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; refine ⟨a, ha, ?_⟩
      dsimp only; rw [hf_const a ha]; dsimp only [g]; rw [Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun y _ ↦ by simp; ring
  have hHp : M.hamiltonian x p = c + sInf S := by
    have h1 := hH_eq 1; rw [one_smul] at h1
    have himg : (fun s : ℝ ↦ c + 1 * s) '' S = (c + ·) '' S := by ext; simp
    rw [h1, himg]
    refine le_antisymm ?_
      (le_csInf (hS_ne.image _) (by rintro _ ⟨s, hs, rfl⟩; linarith [csInf_le hS_bdd hs]))
    have hbdd_c : BddBelow ((c + ·) '' S) :=
      ⟨c + sInf S, by rintro _ ⟨s, hs, rfl⟩; linarith [csInf_le hS_bdd hs]⟩
    have hle : sInf ((c + ·) '' S) - c ≤ sInf S :=
      le_csInf hS_ne fun s hs ↦ sub_le_iff_le_add'.mpr (csInf_le hbdd_c ⟨s, hs, rfl⟩)
    linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have himg : (fun s : ℝ ↦ c + 0 * s) '' S = {c} := by
      ext v; simp only [zero_mul, add_zero, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨s, hs⟩ := hS_ne; ⟨s, hs, h.symm⟩⟩
    rw [hH_eq 0, himg, csInf_singleton, zero_mul, sub_self]
  · have hbdd_t : BddBelow ((fun s : ℝ ↦ c + t * s) '' S) :=
      ⟨c + t * sInf S, by
        rintro _ ⟨s, hs, rfl⟩
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (csInf_le hS_bdd hs) ht_pos.le)⟩
    have hHt : M.hamiltonian x (t • p) = c + t * sInf S := by
      rw [hH_eq t]; refine le_antisymm ?_ (le_csInf (hS_ne.image _) ?_)
      · have hle : (sInf ((fun s : ℝ ↦ c + t * s) '' S) - c) / t ≤ sInf S :=
          le_csInf hS_ne fun s hs ↦ (div_le_iff₀ ht_pos).mpr
            (by linarith [csInf_le hbdd_t ⟨s, hs, rfl⟩])
        linarith [(div_le_iff₀ ht_pos).mp hle]
      · rintro _ ⟨s, hs, rfl⟩
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (csInf_le hS_bdd hs) ht_pos.le)
    rw [hHt, hHp]; ring

/-- Along any nonzero ray `p` where `M.hamiltonian x` is `C^2`, the directional second derivative
`fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p p p` vanishes (violating strict concavity). -/
theorem second_fderiv_ray_zero_of_action_independent {d : ℕ} (M : FiniteStateMFG d)
    (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet) (x : Fin d)
    {c : ℝ} (hf_const : ∀ a ∈ AdmissibleRateVec M.rateSet x, M.runningActionCost x a = c)
    {p : EuclideanSpace ℝ (Fin d)} (hH_c2 : ContDiffAt ℝ 2 (M.hamiltonian x) p) :
    fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p p p = 0 := by
  let φ : ℝ → ℝ := fun t ↦ M.hamiltonian x (t • p)
  have hd_aff : deriv (deriv φ) 1 = 0 := by
    have hd1 : deriv φ =ᶠ[𝓝 (1 : ℝ)] fun _ : ℝ ↦ M.hamiltonian x p - c := by
      filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t (ht : 0 < t)
      have hev : φ =ᶠ[𝓝 t] fun s : ℝ ↦ c + s * (M.hamiltonian x p - c) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
        have hh := hamiltonian_smul_eq_of_action_independent M hA_ne hA_comp x hf_const p hs.le
        dsimp only [φ]; linarith
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun s : ℝ ↦ c + s * (M.hamiltonian x p - c))
          (M.hamiltonian x p - c) t := by
        simpa using (hasDerivAt_const t c).fun_add ((hasDerivAt_id' t).mul_const _)
      exact hd.deriv
    rw [hd1.deriv_eq]
    exact (hasDerivAt_const (1 : ℝ) (M.hamiltonian x p - c)).deriv
  have hdiff_near : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (M.hamiltonian x) q :=
    (hH_c2.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  have ht_tend : Tendsto (fun t : ℝ ↦ t • p) (𝓝 (1 : ℝ)) (𝓝 p) :=
    ((tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 (1 : ℝ)) (𝓝 1)).smul_const p).mono_right
      (by rw [one_smul])
  have hdφ_near : deriv φ =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ fderiv ℝ (M.hamiltonian x) (t • p) p := by
    filter_upwards [ht_tend.eventually hdiff_near] with t ht
    have harg : HasDerivAt (fun s : ℝ ↦ s • p) p t := by
      simpa using (hasDerivAt_id' t).smul_const p
    exact (ht.hasFDerivAt.comp_hasDerivAt t harg).deriv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (M.hamiltonian x)) p :=
    (hH_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hcomp_deriv : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (M.hamiltonian x) (t • p) p)
      (fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p p p) 1 := by
    have harg : HasDerivAt (fun s : ℝ ↦ s • p) p 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).smul_const p
    have hfd1 : HasFDerivAt (fderiv ℝ (M.hamiltonian x))
        (fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p) ((1 : ℝ) • p) := by
      simpa using hfd_diff.hasFDerivAt
    have h1 := (hfd1.comp_hasDerivAt 1 harg).clm_apply (hasDerivAt_const 1 p)
    simpa [Function.comp_def] using h1
  have h2 := hdφ_near.deriv_eq.trans hcomp_deriv.deriv
  linarith

/-- The stated 4-state cybersecurity model (`csMFG`) fails `IsRegularMFG` whenever `rateSet`
contains at least two distinct transition rates. -/
theorem csMFG_not_isRegularMFG (T k_D k_I : ℝ) {rateSet : Set ℝ}
    (γ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (κ : EuclideanSpace ℝ (Fin 1)) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ rateSet) (hr₂ : r₂ ∈ rateSet)
    (hne : r₁ ≠ r₂) :
    ¬ IsRegularMFG (csMFG T k_D k_I rateSet γ κ) :=
  not_isRegularMFG_of_action_independent (by norm_num) (csMFG T k_D k_I rateSet γ κ) 0 hr₁ hr₂
    hne fun _ _ _ _ ↦ rfl

/-- The stated 4-state cybersecurity family (`csFamily`) fails `IsParametricRegular` whenever
`rateSet` contains at least two distinct transition rates. -/
theorem csFamily_not_isParametricRegular (T k_D k_I : ℝ) {rateSet : Set ℝ}
    (γ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ rateSet) (hr₂ : r₂ ∈ rateSet) (hne : r₁ ≠ r₂) :
    ¬ IsParametricRegular (csFamily T k_D k_I rateSet γ) := fun hreg ↦
  csMFG_not_isRegularMFG T k_D k_I γ 0 hr₁ hr₂ hne
    (hreg.isRegularMFG (show (0 : EuclideanSpace ℝ (Fin 1)) ∈
      (csFamily T k_D k_I rateSet γ).paramSet from by simp [csFamily_paramSet]))

/-- In `csMFG`, `hamiltonian x` is not differentiable at `0` when `rateSet` is compact with at
least two distinct rates. -/
theorem csMFG_hamiltonian_not_differentiableAt_zero (T k_D k_I : ℝ) {rateSet : Set ℝ}
    (hA_comp : IsCompact rateSet)
    (γ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (κ : EuclideanSpace ℝ (Fin 1)) (x : Fin 4) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ rateSet)
    (hr₂ : r₂ ∈ rateSet) (hne : r₁ ≠ r₂) :
    ¬ DifferentiableAt ℝ ((csMFG T k_D k_I rateSet γ κ).hamiltonian x) 0 :=
  not_differentiableAt_zero_hamiltonian_of_action_independent (by norm_num)
    (csMFG T k_D k_I rateSet γ κ) hA_comp x hr₁ hr₂ hne fun _ _ ↦ rfl

/-- Any two-action binary control Hamiltonian `p ↦ min (c + ⟪q₀, p⟫) (c + ⟪q₁, p⟫)` with
`q₀ ≠ q₁` is not differentiable at `p = 0` (hence not `C^2` on any neighborhood of `0`). -/
theorem binaryHamiltonian_not_differentiableAt_zero {d : ℕ} (c : ℝ)
    {q₀ q₁ : EuclideanSpace ℝ (Fin d)} (hq : q₀ ≠ q₁) :
    ¬ DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d) ↦ min (c + ⟪q₀, p⟫) (c + ⟪q₁, p⟫)) 0 := by
  intro hdiff
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ min (c + ⟪q₀, p⟫) (c + ⟪q₁, p⟫)
  let v : EuclideanSpace ℝ (Fin d) := q₀ - q₁
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hq
  have hv_pos : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv_ne
  have hq_lt : ⟪q₁, v⟫ < ⟪q₀, v⟫ := by
    have hsub : ⟪q₀, v⟫ - ⟪q₁, v⟫ = ⟪v, v⟫ := by rw [← inner_sub_left]
    linarith
  have hline : HasDerivAt (fun t : ℝ ↦ h (t • v)) (fderiv ℝ h 0 v) 0 := by
    have harg : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
    have hfd : HasFDerivAt h (fderiv ℝ h 0) ((0 : ℝ) • v) := by simpa using hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 harg
  have hr : HasDerivWithinAt (fun t : ℝ ↦ h (t • v)) ⟪q₁, v⟫ (Ici 0) 0 := by
    have heq : EqOn (fun t : ℝ ↦ h (t • v)) (fun t : ℝ ↦ c + t * ⟪q₁, v⟫) (Ici 0) :=
      fun t (ht : 0 ≤ t) ↦ by
        dsimp only [h]; rw [inner_smul_right, inner_smul_right]
        exact min_eq_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_lt.le ht))
    have hd : HasDerivWithinAt (fun t : ℝ ↦ c + t * ⟪q₁, v⟫) ⟪q₁, v⟫ (Ici 0) 0 := by
      have hsum := (hasDerivAt_const 0 c).fun_add ((hasDerivAt_id' 0).mul_const ⟪q₁, v⟫)
      rw [zero_add, one_mul] at hsum; exact hsum.hasDerivWithinAt
    exact hd.congr heq (heq le_rfl)
  have hl : HasDerivWithinAt (fun t : ℝ ↦ h (t • v)) ⟪q₀, v⟫ (Iic 0) 0 := by
    have heq : EqOn (fun t : ℝ ↦ h (t • v)) (fun t : ℝ ↦ c + t * ⟪q₀, v⟫) (Iic 0) :=
      fun t (ht : t ≤ 0) ↦ by
        dsimp only [h]; rw [inner_smul_right, inner_smul_right]
        exact min_eq_left (add_le_add le_rfl (mul_le_mul_of_nonpos_left hq_lt.le ht))
    have hd : HasDerivWithinAt (fun t : ℝ ↦ c + t * ⟪q₀, v⟫) ⟪q₀, v⟫ (Iic 0) 0 := by
      have hsum := (hasDerivAt_const 0 c).fun_add ((hasDerivAt_id' 0).mul_const ⟪q₀, v⟫)
      rw [zero_add, one_mul] at hsum; exact hsum.hasDerivWithinAt
    exact hd.congr heq (heq le_rfl)
  have h1 : ⟪q₁, v⟫ = fderiv ℝ h 0 v :=
    (hr.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hline.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))
  have h2 : ⟪q₀, v⟫ = fderiv ℝ h 0 v :=
    (hl.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hline.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0))
  linarith

/-- The binary control Hamiltonian `csBinaryHamiltonian f q₀ q₁ x` is not differentiable at `0`
(and hence not `ContDiffAt ℝ 2` at `0`) whenever `q₀ x ≠ q₁ x`, and has equal minimizing objective
values at `0` for `q₀ x` and `q₁ x`. -/
theorem csBinaryHamiltonian_nonregular {f : Fin 4 → ℝ}
    {q₀ q₁ : Fin 4 → EuclideanSpace ℝ (Fin 4)} {x : Fin 4} (hq : q₀ x ≠ q₁ x) :
    (f x + ⟪q₀ x, 0⟫ = f x + ⟪q₁ x, 0⟫) ∧
      ¬ DifferentiableAt ℝ (csBinaryHamiltonian f q₀ q₁ x) 0 ∧
      ¬ ContDiffAt ℝ 2 (csBinaryHamiltonian f q₀ q₁ x) 0 := by
  have heq : csBinaryHamiltonian f q₀ q₁ x =
      fun p ↦ min (f x + ⟪q₀ x, p⟫) (f x + ⟪q₁ x, p⟫) :=
    funext fun p ↦ csBinaryHamiltonian_apply f q₀ q₁ x p
  have hnd : ¬ DifferentiableAt ℝ (csBinaryHamiltonian f q₀ q₁ x) 0 := by
    rw [heq]; exact binaryHamiltonian_not_differentiableAt_zero (f x) hq
  exact ⟨by simp, hnd, fun hc ↦ hnd (hc.differentiableAt (by simp))⟩

/-- Off the switching hyperplane `⟪q₀ x - q₁ x, p⟫ = 0`, `csBinaryHamiltonian f q₀ q₁ x` is
locally affine, so its second Fréchet derivative vanishes identically (violating strict concavity
for every `C2H > 0`). -/
theorem csBinaryHamiltonian_second_fderiv_zero_off_hyperplane {f : Fin 4 → ℝ}
    {q₀ q₁ : Fin 4 → EuclideanSpace ℝ (Fin 4)} {x : Fin 4} {p : EuclideanSpace ℝ (Fin 4)}
    (hp : ⟪q₀ x - q₁ x, p⟫ ≠ 0) :
    fderiv ℝ (fderiv ℝ (csBinaryHamiltonian f q₀ q₁ x)) p = 0 := by
  have hloc : ∃ U ∈ 𝓝 p, IsOpen U ∧ ∃ q_sel : EuclideanSpace ℝ (Fin 4),
      ∀ r ∈ U, csBinaryHamiltonian f q₀ q₁ x r = f x + ⟪q_sel, r⟫ := by
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · refine ⟨{r | ⟪q₀ x, r⟫ < ⟪q₁ x, r⟫}, ?_, ?_, q₀ x, fun r hr ↦ ?_⟩
      · have hopen : IsOpen {r : EuclideanSpace ℝ (Fin 4) | ⟪q₀ x, r⟫ < ⟪q₁ x, r⟫} :=
          isOpen_lt ((innerSL ℝ (q₀ x)).continuous) ((innerSL ℝ (q₁ x)).continuous)
        have hp_mem : ⟪q₀ x, p⟫ < ⟪q₁ x, p⟫ := by rw [inner_sub_left] at hlt; linarith
        exact hopen.mem_nhds hp_mem
      · exact isOpen_lt ((innerSL ℝ (q₀ x)).continuous) ((innerSL ℝ (q₁ x)).continuous)
      · exact min_eq_left (add_le_add le_rfl hr.le)
    · refine ⟨{r | ⟪q₁ x, r⟫ < ⟪q₀ x, r⟫}, ?_, ?_, q₁ x, fun r hr ↦ ?_⟩
      · have hopen : IsOpen {r : EuclideanSpace ℝ (Fin 4) | ⟪q₁ x, r⟫ < ⟪q₀ x, r⟫} :=
          isOpen_lt ((innerSL ℝ (q₁ x)).continuous) ((innerSL ℝ (q₀ x)).continuous)
        have hp_mem : ⟪q₁ x, p⟫ < ⟪q₀ x, p⟫ := by rw [inner_sub_left] at hgt; linarith
        exact hopen.mem_nhds hp_mem
      · exact isOpen_lt ((innerSL ℝ (q₁ x)).continuous) ((innerSL ℝ (q₀ x)).continuous)
      · exact min_eq_right (add_le_add le_rfl hr.le)
  obtain ⟨U, hU_nhds, hU_open, q_sel, hU_eq⟩ := hloc
  have hfd1 : fderiv ℝ (csBinaryHamiltonian f q₀ q₁ x) =ᶠ[𝓝 p]
      fun _ ↦ (innerSL ℝ q_sel : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) := by
    filter_upwards [hU_nhds] with r hr
    have hev : csBinaryHamiltonian f q₀ q₁ x =ᶠ[𝓝 r] fun s ↦ f x + ⟪q_sel, s⟫ :=
      Filter.eventually_of_mem (hU_open.mem_nhds hr) hU_eq
    rw [hev.fderiv_eq]
    have h1 := ((hasFDerivAt_const (f x) r).fun_add (innerSL ℝ q_sel).hasFDerivAt)
    rw [zero_add] at h1; exact h1.fderiv
  rw [hfd1.fderiv_eq]
  exact (hasFDerivAt_const (innerSL ℝ q_sel : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) p).fderiv

/-! ## 2. Example 2: Arbitrary-Dimension Quadratic Model -/

/-- High-dimensional quadratic MFG family (`\label{sec:num-exps}`, Example 2) in arbitrary state
and parameter dimension `d`: `T = 1`, `rateSet = [1, 3]`, `f(x, a) = 4 ∑_{y ≠ x} (a_y - 2)^2`,
`F(x, η) = η_x`, `K = [0, 1]^d`, and `g_κ(x, η) = κ_x + η_x`. -/
@[expose] def quadraticFamily (d : ℕ) : ParametricMFGFamily d d where
  horizon := 1
  rateSet := Icc (1 : ℝ) 3
  runningActionCost := fun x a ↦ 4 * ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2
  runningMeanFieldCost := fun x η ↦ η.ofLp x
  paramSet := {κ : EuclideanSpace ℝ (Fin d) | ∀ x : Fin d, κ.ofLp x ∈ Icc 0 1}
  paramTerminalCost := fun κ x η ↦ κ.ofLp x + η.ofLp x
  rateSelector := fun x p ↦
    WithLp.toLp 2 (fun y : Fin d ↦
      if y = x then -∑ z ∈ Finset.univ.erase x, max 1 (min 3 (2 - (p.ofLp z - p.ofLp x) / 8))
      else max 1 (min 3 (2 - (p.ofLp y - p.ofLp x) / 8)))

@[simp, grind =] theorem quadraticFamily_horizon (d : ℕ) :
    (quadraticFamily d).horizon = 1 := rfl

@[simp, grind =] theorem quadraticFamily_rateSet (d : ℕ) :
    (quadraticFamily d).rateSet = Icc (1 : ℝ) 3 := rfl

@[simp, grind =] theorem quadraticFamily_runningActionCost (d : ℕ) (x : Fin d)
    (a : EuclideanSpace ℝ (Fin d)) :
    (quadraticFamily d).runningActionCost x a =
      4 * ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2 := rfl

@[simp, grind =] theorem quadraticFamily_runningMeanFieldCost (d : ℕ) (x : Fin d)
    (η : EuclideanSpace ℝ (Fin d)) :
    (quadraticFamily d).runningMeanFieldCost x η = η.ofLp x := rfl

@[simp, grind =] theorem quadraticFamily_paramSet (d : ℕ) :
    (quadraticFamily d).paramSet =
      {κ : EuclideanSpace ℝ (Fin d) | ∀ x : Fin d, κ.ofLp x ∈ Icc 0 1} := rfl

@[simp, grind =] theorem quadraticFamily_paramTerminalCost (d : ℕ)
    (κ : EuclideanSpace ℝ (Fin d)) (x : Fin d) (η : EuclideanSpace ℝ (Fin d)) :
    (quadraticFamily d).paramTerminalCost κ x η = κ.ofLp x + η.ofLp x := rfl

private theorem quadraticFamily_isOptimalRateSelector (d : ℕ) (x : Fin d)
    (p : EuclideanSpace ℝ (Fin d)) :
    IsOptimalRateSelector (quadraticFamily d).rateSet (quadraticFamily d).runningActionCost
      (quadraticFamily d).rateSelector x p := by
  let γ := (quadraticFamily d).rateSelector x p
  have hγ_off : ∀ {y : Fin d}, y ≠ x →
      γ.ofLp y = max 1 (min 3 (2 - (p.ofLp y - p.ofLp x) / 8)) := fun {y} hy ↦ by
    change (if y = x then _ else _) = _; exact ite_eq_right_iff.mpr fun h ↦ (hy h).elim
  have hmem : γ ∈ AdmissibleRateVec (Icc 1 3) x := by
    refine ⟨fun y hy ↦ by rw [hγ_off hy]; exact ⟨le_max_left _ _, max_le (by norm_num)
      (min_le_left _ _)⟩, ?_⟩
    change (if x = x then _ else _) = -∑ z ∈ Finset.univ.erase x, _
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    exact congrArg (-·) (Finset.sum_congr rfl fun z hz ↦ (hγ_off (Finset.ne_of_mem_erase hz)).symm)
  refine ⟨hmem, fun a ha hne ↦ ?_⟩
  have hquad : ∀ u ∈ Icc (1 : ℝ) 3, ∀ q : ℝ, let u₀ := max 1 (min 3 (2 - q / 8));
      4 * (u₀ - 2) ^ 2 + u₀ * q ≤ 4 * (u - 2) ^ 2 + u * q ∧
        (u ≠ u₀ → 4 * (u₀ - 2) ^ 2 + u₀ * q < 4 * (u - 2) ^ 2 + u * q) := fun u hu q ↦ by
    set u₀ : ℝ := max 1 (min 3 (2 - q / 8))
    have hdiff : (4 * (u - 2) ^ 2 + u * q) - (4 * (u₀ - 2) ^ 2 + u₀ * q) =
        4 * (u - u₀) ^ 2 + 8 * (u₀ - (2 - q / 8)) * (u - u₀) := by ring
    have hcross : 0 ≤ (u₀ - (2 - q / 8)) * (u - u₀) := by
      by_cases h1 : 2 - q / 8 ≤ 1
      · rw [show u₀ = 1 by dsimp [u₀]; rw [min_eq_right (by linarith), max_eq_left h1]]
        exact mul_nonneg (by linarith) (by linarith [hu.1])
      · by_cases h3 : 3 ≤ 2 - q / 8
        · rw [show u₀ = 3 by dsimp [u₀]; rw [min_eq_left h3, max_eq_right (by norm_num)]]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hu.2])
        · rw [show u₀ = 2 - q / 8 by
            dsimp [u₀]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]]; simp
    exact ⟨by linarith [sq_nonneg (u - u₀)],
      fun hneq ↦ by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)]⟩
  have hinner_eq : ∀ b ∈ AdmissibleRateVec (Icc 1 3) x,
      ⟪b, p⟫ = ∑ y ∈ Finset.univ.erase x, b.ofLp y * (p.ofLp y - p.ofLp x) := fun b hb ↦ by
    rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hb.2]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_neg, Finset.mul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  change (4 * ∑ y ∈ Finset.univ.erase x, (γ.ofLp y - 2) ^ 2) + ⟪γ, p⟫ <
    (4 * ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2) + ⟪a, p⟫
  rw [hinner_eq γ hmem, hinner_eq a ha, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hex_ne : ∃ y ∈ Finset.univ.erase x, a.ofLp y ≠ γ.ofLp y := by
    by_contra hall; push Not at hall; apply hne; ext y
    by_cases hy : y = x
    · subst hy; rw [ha.2, hmem.2]; exact congrArg (-·) (Finset.sum_congr rfl fun z hz ↦ hall z hz)
    · exact hall y (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
  obtain ⟨y₀, hy₀, hne_y₀⟩ := hex_ne
  refine Finset.sum_lt_sum (fun y hy ↦ ?_) ⟨y₀, hy₀, ?_⟩
  · have hyx := Finset.ne_of_mem_erase hy
    rw [hγ_off hyx]; exact (hquad (a.ofLp y) (ha.1 y hyx) (p.ofLp y - p.ofLp x)).1
  · have hyx := Finset.ne_of_mem_erase hy₀
    rw [hγ_off hyx] at hne_y₀ ⊢
    exact (hquad (a.ofLp y₀) (ha.1 y₀ hyx) (p.ofLp y₀ - p.ofLp x)).2 hne_y₀

private theorem quadraticFamily_hamiltonian_eq_on_box (d : ℕ) (κ : EuclideanSpace ℝ (Fin d))
    (x : Fin d) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ openGradBox d 7 x) :
    ((quadraticFamily d).toMFG κ).hamiltonian x p =
      ∑ y ∈ Finset.univ.erase x, (2 * p.ofLp y - (p.ofLp y) ^ 2 / 16) := by
  let M := (quadraticFamily d).toMFG κ
  let p₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun y : Fin d ↦ if y = x then 0 else p.ofLp y)
  have hp₀_sub : p₀ ∈ gradSubspace x := by simp [p₀]
  rw [M.hamiltonian_congr_offDiag x (p₂ := p₀) (fun y hy ↦ by simp [p₀, hy]),
    M.hamiltonian_eq_of_isOptimalRateSelector hp₀_sub
      (quadraticFamily_isOptimalRateSelector d x p₀),
    (sum_erase_mul_eq_inner _ hp₀_sub).symm]
  change (4 * ∑ y ∈ Finset.univ.erase x, ((M.rateSelector x p₀).ofLp y - 2) ^ 2) +
      ∑ y ∈ Finset.univ.erase x, (M.rateSelector x p₀).ofLp y * p₀.ofLp y = _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyx : y ≠ x := Finset.ne_of_mem_erase hy
  have hp_lt := abs_lt.mp (hp y hyx)
  have hp₀_y : p₀.ofLp y = p.ofLp y := by simp [p₀, hyx]
  have hp₀_x : p₀.ofLp x = 0 := by simp [p₀]
  have hγ_y : (M.rateSelector x p₀).ofLp y = 2 - p.ofLp y / 8 := by
    change (if y = x then _ else max 1 (min 3 (2 - (p₀.ofLp y - p₀.ofLp x) / 8))) = _
    rw [ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim), hp₀_y, hp₀_x, sub_zero,
      min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [hγ_y, hp₀_y]; ring

/-- **Dimension-free parametric regularity of the quadratic benchmark MFG** (`\label{sec:num-exps}`,
Example 2): for every state/parameter dimension `d ≥ 1`, `quadraticFamily d` satisfies
`IsParametricRegular` with `W = 3 < W' = 7`, `C2H = 1 / 16`, `L_H2 = 0`, `L_F = 0`, `L_g = 0`, and
`C_κ = 1`. -/
theorem quadraticFamily_isParametricRegular :
    ∀ {d : ℕ} [NeZero d], IsParametricRegular (quadraticFamily d) := by
  intro d _
  let fam := quadraticFamily d
  let ed : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have hcomp_param : IsCompact fam.paramSet := by
    have heq : fam.paramSet = ed ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
      ext κ
      change (∀ x : Fin d, κ.ofLp x ∈ Icc 0 1) ↔
        ∀ x ∈ Set.univ, ((EuclideanSpace.equiv (Fin d) ℝ) κ) x ∈ Icc 0 1
      simp [EuclideanSpace.equiv]
    rw [heq]
    exact ed.isClosedEmbedding.isCompact_preimage (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hosc : ∀ κ ∈ fam.paramSet, (fam.toMFG κ).oscBoundAt 2 ≤ 3 := fun κ hκ ↦ by
    have hle := (fam.toMFG κ).oscBoundAt_le (r₀ := 2) (by norm_num : (2 : ℝ) ∈ Icc 1 3)
      zero_le_one (gLo := 0) (gHi := 2) (fLo := 0) (fConstHi := 0) (FLo := 0) (FHi := 1)
      (fun x η ↦ add_nonneg (hκ x).1 (η.nonneg x))
      (fun x η ↦ by
        change κ.ofLp x + (η : EuclideanSpace ℝ (Fin d)).ofLp x ≤ 2
        linarith [(hκ x).2, η.le_one x])
      (fun x a _ ↦ show 0 ≤ 4 * ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2 from
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (fun x ↦ by
        change 4 * ∑ y ∈ Finset.univ.erase x, ((constRateVec x 2).ofLp y - 2) ^ 2 ≤ 0
        exact (mul_eq_zero_of_right 4 (Finset.sum_eq_zero fun y hy ↦ by
          simp [constRateVec_ofLp, Finset.ne_of_mem_erase hy])).le)
      (fun x η ↦ η.nonneg x) (fun x η ↦ η.le_one x)
    rw [ParametricMFGFamily.toMFG_horizon, quadraticFamily_horizon] at hle
    norm_num at hle; exact hle
  have hH_quad : ∀ κ : EuclideanSpace ℝ (Fin d), ∀ x : Fin d,
      ContDiffOn ℝ 2 ((fam.toMFG κ).hamiltonian x) (openGradBox d 7 x) ∧
      LipschitzOnWith 0 (fderiv ℝ (fderiv ℝ ((fam.toMFG κ).hamiltonian x))) (closedGradBox d 3 x) ∧
      ∀ p ∈ closedGradBox d 3 x, ∀ v ∈ gradSubspace x,
        fderiv ℝ (fderiv ℝ ((fam.toMFG κ).hamiltonian x)) p v v ≤
          -2 * (1 / 16 : ℝ) * ‖v‖ ^ 2 := by
    intro κ x
    let Q (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
      ∑ y ∈ Finset.univ.erase x, (2 * p.ofLp y - (p.ofLp y) ^ 2 / 16)
    have hEqOn : EqOn ((fam.toMFG κ).hamiltonian x) Q (openGradBox d 7 x) := fun p hp ↦
      quadraticFamily_hamiltonian_eq_on_box d κ x hp
    have hQ_smooth : ContDiff ℝ 2 Q := ContDiff.sum fun y _ ↦ by
      have hp := (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff (n := 2)
      exact (contDiff_const.mul hp).sub ((hp.pow 2).div_const 16)
    let L1 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      ∑ y ∈ Finset.univ.erase x,
        (2 : ℝ) • (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    let B2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      ∑ y ∈ Finset.univ.erase x,
        (-(1 / 8 : ℝ)) • ((EuclideanSpace.proj y : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    have hQ_fderiv : ∀ p : EuclideanSpace ℝ (Fin d), HasFDerivAt Q (L1 + B2 p) p := fun p ↦ by
      have hterm : ∀ y ∈ Finset.univ.erase x,
          HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦ 2 * q.ofLp y - (q.ofLp y) ^ 2 / 16)
            ((2 : ℝ) • (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) +
              (-(1 / 8 : ℝ)) • (p.ofLp y •
                (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))) p := fun y _ ↦ by
        have hp_d := (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt (x := p)
        have hsq := (hp_d.pow 2).const_mul (1 / 16 : ℝ)
        rw [show (fun q : EuclideanSpace ℝ (Fin d) ↦ 2 * q.ofLp y - (q.ofLp y) ^ 2 / 16) =
            fun q ↦ 2 * q.ofLp y - (1 / 16 : ℝ) * (q.ofLp y) ^ 2 from funext fun _ ↦ by ring]
        refine ((hp_d.const_mul (2 : ℝ)).sub hsq).congr_fderiv ?_
        have hp_eq : (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) p = p.ofLp y := rfl
        rw [hp_eq, show (2 : ℕ) - 1 = 1 from rfl, pow_one, two_nsmul]
        module
      refine (HasFDerivAt.fun_sum hterm).congr_fderiv ?_
      dsimp only [L1, B2]
      rw [Finset.sum_add_distrib]
      congr 1
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply]
      rfl
    have hH_eq_fderiv2 : ∀ p ∈ closedGradBox d 3 x,
        fderiv ℝ (fderiv ℝ ((fam.toMFG κ).hamiltonian x)) p = B2 := fun p hp ↦ by
      have hfd1_ev : fderiv ℝ ((fam.toMFG κ).hamiltonian x) =ᶠ[𝓝 p] fderiv ℝ Q := by
        filter_upwards [(isOpen_openGradBox d 7 x).mem_nhds
          (closedGradBox_subset_openGradBox (by norm_num : (3 : ℝ) < 7) x hp)] with q hq
        have heq_fd : Filter.EventuallyEq (𝓝 q) ((fam.toMFG κ).hamiltonian x) Q :=
          Filter.eventually_of_mem ((isOpen_openGradBox d 7 x).mem_nhds hq) hEqOn
        exact heq_fd.fderiv_eq
      rw [hfd1_ev.fderiv_eq,
        show fderiv ℝ Q = fun q ↦ L1 + B2 q from funext fun q ↦ (hQ_fderiv q).fderiv]
      have h1 := (hasFDerivAt_const L1 p).add B2.hasFDerivAt
      rw [zero_add] at h1; exact h1.fderiv
    refine ⟨hQ_smooth.contDiffOn.congr hEqOn,
      LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ by
        rw [hH_eq_fderiv2 p hp, hH_eq_fderiv2 q hq, dist_self]; simp,
      fun p hp v hv ↦ ?_⟩
    rw [hH_eq_fderiv2 p hp]
    have hB2_eval : B2 v v = -(1 / 8 : ℝ) * ‖v‖ ^ 2 := by
      have hsum : B2 v v = ∑ y ∈ Finset.univ.erase x, -(1 / 8 : ℝ) * (v.ofLp y * v.ofLp y) := by
        simp [B2, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
      rw [hsum, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ x), show v.ofLp x = 0 from hv,
        zero_pow two_ne_zero, zero_add]
      exact congrArg _ (Finset.sum_congr rfl fun y _ ↦ (sq (v.ofLp y)).symm)
    rw [hB2_eval]; linarith
  have h2_mem : (2 : ℝ) ∈ fam.rateSet := by change (2 : ℝ) ∈ Icc 1 3; norm_num
  have hF_lip : ∀ x : Fin d,
      LipschitzOnWith 0 (fderiv ℝ (fam.runningMeanFieldCost x)) (probSimplexSet d) := fun x ↦ by
    have hfd : fderiv ℝ (fam.runningMeanFieldCost x) =
        fun _ ↦ (EuclideanSpace.proj x : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
      ext p v; exact congrArg (· v)
        (EuclideanSpace.proj x : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.fderiv
    rw [hfd]
    exact LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp
  have hg_lip : ∀ (κ : EuclideanSpace ℝ (Fin d)) (x : Fin d),
      LipschitzOnWith 0 (fderiv ℝ (fam.paramTerminalCost κ x)) (probSimplexSet d) := fun κ x ↦ by
    have hfd : fderiv ℝ (fam.paramTerminalCost κ x) =
        fun _ ↦ (EuclideanSpace.proj x : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
      ext p v
      have h1 := (hasFDerivAt_const (κ.ofLp x) p).add
        (EuclideanSpace.proj x : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
      rw [zero_add] at h1
      exact congrArg (· v) h1.fderiv
    rw [hfd]
    exact LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp
  refine ⟨hcomp_param, zero_lt_one, ⟨2, h2_mem⟩, isCompact_Icc,
    fun a (ha : a ∈ Icc (1 : ℝ) 3) ↦ by change 0 ≤ a; linarith [ha.1],
    fun x ↦ by
      change ContinuousOn (fun a : EuclideanSpace ℝ (Fin d) ↦
        4 * ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2) (AdmissibleRateVec (Icc 1 3) x)
      exact (continuous_const.mul (continuous_finsetSum _ fun y _ ↦
        ((EuclideanSpace.proj y).continuous.sub continuous_const).pow 2)).continuousOn,
    quadraticFamily_isOptimalRateSelector d,
    fun x _ _ ↦ (EuclideanSpace.proj x : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt,
    ⟨0, hF_lip⟩,
    fun η₁ η₂ ↦ by
      change 0 ≤ ∑ x : Fin d, ((η₁ : EuclideanSpace ℝ (Fin d)).ofLp x -
        (η₂ : EuclideanSpace ℝ (Fin d)).ofLp x) *
        ((η₁ : EuclideanSpace ℝ (Fin d)).ofLp x - (η₂ : EuclideanSpace ℝ (Fin d)).ofLp x)
      exact Finset.sum_nonneg fun x _ ↦ mul_self_nonneg _,
    ⟨0, fun κ _ x ↦ ⟨fun _ _ ↦ (differentiableAt_const (κ.ofLp x)).add
      (EuclideanSpace.proj x : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt,
      hg_lip κ x⟩⟩,
    fun κ _ η₁ η₂ ↦ by
      change 0 ≤ ∑ x : Fin d, ((κ.ofLp x + (η₁ : EuclideanSpace ℝ (Fin d)).ofLp x) -
        (κ.ofLp x + (η₂ : EuclideanSpace ℝ (Fin d)).ofLp x)) *
        ((η₁ : EuclideanSpace ℝ (Fin d)).ofLp x - (η₂ : EuclideanSpace ℝ (Fin d)).ofLp x)
      exact Finset.sum_nonneg fun x _ ↦ by
        have : (κ.ofLp x + (η₁ : EuclideanSpace ℝ (Fin d)).ofLp x) -
            (κ.ofLp x + (η₂ : EuclideanSpace ℝ (Fin d)).ofLp x) =
            (η₁ : EuclideanSpace ℝ (Fin d)).ofLp x - (η₂ : EuclideanSpace ℝ (Fin d)).ofLp x := by
          ring
        rw [this]; exact mul_self_nonneg _,
    ⟨3, 7, 1 / 16, 0, by norm_num, by norm_num, ⟨2, h2_mem, hosc⟩, fun κ _ x ↦ hH_quad κ x⟩,
    ⟨1, zero_lt_one, fun κ₁ _ κ₂ _ x _ _ ↦ by
      change |(κ₁.ofLp x + _) - (κ₂.ofLp x + _)| ≤ 1 * ‖κ₁ - κ₂‖
      rw [one_mul, show (κ₁.ofLp x + _) - (κ₂.ofLp x + _) = (κ₁ - κ₂).ofLp x by
        rw [PiLp.sub_apply]; ring]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (κ₁ - κ₂) x⟩⟩

/-- Parametric regularity of the quadratic benchmark in dimension `d = 3`. -/
theorem quadraticFamily_regular_3 : IsParametricRegular (quadraticFamily 3) :=
  quadraticFamily_isParametricRegular

/-- Parametric regularity of the quadratic benchmark in dimension `d = 4`. -/
theorem quadraticFamily_regular_4 : IsParametricRegular (quadraticFamily 4) :=
  quadraticFamily_isParametricRegular

/-- Parametric regularity of the quadratic benchmark in dimension `d = 5`. -/
theorem quadraticFamily_regular_5 : IsParametricRegular (quadraticFamily 5) :=
  quadraticFamily_isParametricRegular

/-- Parametric regularity of the quadratic benchmark in dimension `d = 10`. -/
theorem quadraticFamily_regular_10 : IsParametricRegular (quadraticFamily 10) :=
  quadraticFamily_isParametricRegular

/-- Parametric regularity of the quadratic benchmark in dimension `d = 20`. -/
theorem quadraticFamily_regular_20 : IsParametricRegular (quadraticFamily 20) :=
  quadraticFamily_isParametricRegular

/-- **Joint non-vacuity of the quadratic benchmark** for every `d ≥ 1`: simultaneously witnesses
a concrete domain point `(0, basisSimplex 0, 0)` and Dirac probability measure `ρ₀` supported on
`flowMapDomainSet (quadraticFamily d)`, and verifies `IsParametricRegular`, joint Lipschitz
continuity (`flowMap_jointly_lipschitz`), uniform ReLU approximation (`appx_flow_map`), and
measurable approximate-ERM sample complexity (`sample_complexity`) on `quadraticFamily d`. -/
theorem quadraticFamily_joint_nonvacuity (d : ℕ) [NeZero d] :
    let fam := quadraticFamily d
    let η₀ : ProbSimplex d := basisSimplex 0
    let κ₀ : EuclideanSpace ℝ (Fin d) := 0
    let x₀ : Fin (d + d + 1) → ℝ := flowMapInput 0 η₀ κ₀
    let ρ₀ : Measure (Fin (d + d + 1) → ℝ) := Measure.dirac x₀
    let L : ℕ := 2 * ⌈Real.log ((d + d + 1 : ℕ) : ℝ)⌉₊ + 2
    let K : ℝ := (2 : ℝ) ^ (((d : ℝ) + (d : ℝ) + 2) / (2 * ((d : ℝ) + (d : ℝ)) + 8))
    IsParametricRegular fam ∧
      ((0 : ℝ) ∈ Icc 0 fam.horizon ∧ κ₀ ∈ fam.paramSet ∧ x₀ ∈ flowMapDomainSet fam) ∧
      (IsProbabilityMeasure ρ₀ ∧ ρ₀ (flowMapDomainSet fam)ᶜ = 0) ∧
      (∃ C_lip > 0, ∀ t ∈ Icc 0 fam.horizon, ∀ s ∈ Icc 0 fam.horizon,
        ∀ η₁ η₂ : ProbSimplex d, ∀ κ₁ ∈ fam.paramSet, ∀ κ₂ ∈ fam.paramSet,
          ‖fam.flowMap t η₁ κ₁ - fam.flowMap s η₂ κ₂‖ ≤
            C_lip * (|t - s| + ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + ‖κ₁ - κ₂‖)) ∧
      (∃ c_app > 0, ∃ C_app > 0, ∃ B > 0, ∃ c_W > 0, ∃ C_tilde > 0,
        ∃ W : ℕ,
          c_app * (d : ℝ) *
              K ^ ((2 * ((d : ℝ) + (d : ℝ)) + 3) / (2 * ((d : ℝ) + (d : ℝ)) + 4)) ≤ (W : ℝ) ∧
          c_W * (d : ℝ) *
              K ^ ((2 * ((d : ℝ) + (d : ℝ)) + 3) / (2 * ((d : ℝ) + (d : ℝ)) + 4)) ≤ (W : ℝ) ∧
          (∃ Ψ : ReLUNetwork (d + d + 1) d L, InNNClass Ψ W K ∧
            ∀ t ∈ Icc 0 fam.horizon, ∀ η : ProbSimplex d, ∀ κ ∈ fam.paramSet,
              ‖fam.flowMap t η κ - Ψ.evalEuclidean (WithLp.toLp 2 (flowMapInput t η κ))‖ ≤
                C_app * K ^ (-(1 : ℝ) / ((d : ℝ) + (d : ℝ) + 2)) + 1) ∧
          ∀ (ρ : Measure (Fin (d + d + 1) → ℝ)) [IsProbabilityMeasure ρ],
            ρ (flowMapDomainSet fam)ᶜ = 0 →
            ∀ {ε_opt : ℝ}, 0 < ε_opt →
              ∃ Ψ_hat : (Fin 2 → (Fin (d + d + 1) → ℝ)) → ReLUNetwork (d + d + 1) d L,
                AEStronglyMeasurable
                  (fun p : (Fin 2 → (Fin (d + d + 1) → ℝ)) × (Fin (d + d + 1) → ℝ) ↦
                    (Ψ_hat p.1).eval p.2)
                  ((Measure.pi fun _ : Fin 2 ↦ ρ).prod ρ) ∧
                (∀ᵐ S ∂Measure.pi (fun _ : Fin 2 ↦ ρ),
                  IsApproxERM W K ε_opt (fun i ↦ (S i, fam.flowMapRaw (S i))) (Ψ_hat S)) ∧
                (∫ S, populationSqRisk
                    (fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)))
                    fam.flowMapRaw ρ ∂Measure.pi (fun _ : Fin 2 ↦ ρ)) - ε_opt ≤
                  C_tilde * (2 : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (d : ℝ) + 4)) *
                    Real.log (2 : ℝ)) := by
  dsimp only
  have hreg : IsParametricRegular (quadraticFamily d) := quadraticFamily_isParametricRegular
  let η₀ : ProbSimplex d := basisSimplex 0
  let κ₀ : EuclideanSpace ℝ (Fin d) := 0
  let x₀ : Fin (d + d + 1) → ℝ := flowMapInput 0 η₀ κ₀
  have h0_mem : (0 : ℝ) ∈ Icc 0 (quadraticFamily d).horizon := ⟨le_rfl, zero_le_one⟩
  have hκ0_mem : κ₀ ∈ (quadraticFamily d).paramSet := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hx0_mem : x₀ ∈ flowMapDomainSet (quadraticFamily d) :=
    flowMapInput_mem_flowMapDomainSet h0_mem η₀ hκ0_mem
  have hdirac_null : Measure.dirac x₀ (flowMapDomainSet (quadraticFamily d))ᶜ = 0 := by
    rw [Measure.dirac_apply x₀ _, Set.indicator_of_notMem (notMem_compl_iff.mpr hx0_mem)]
  obtain ⟨C_lip, hC_lip, hjlip⟩ := (quadraticFamily d).flowMap_jointly_lipschitz hreg
  obtain ⟨c_app, hc_app, C_app, hC_app, happ⟩ := (quadraticFamily d).appx_flow_map hreg
  let L : ℕ := 2 * ⌈Real.log ((d + d + 1 : ℕ) : ℝ)⌉₊ + 2
  let K : ℝ := (2 : ℝ) ^ (((d : ℝ) + (d : ℝ) + 2) / (2 * ((d : ℝ) + (d : ℝ)) + 8))
  have hK1 : 1 ≤ K := Real.one_le_rpow (by norm_num) (by positivity)
  obtain ⟨B, hB, c_W, hc_W, C_tilde, hC_tilde, hsamp⟩ :=
    (quadraticFamily d).sample_complexity hreg (L := L) le_rfl (c₁ := 1) (c₂ := 1)
      zero_lt_one le_rfl
  let α_W : ℝ := (2 * ((d : ℝ) + (d : ℝ)) + 3) / (2 * ((d : ℝ) + (d : ℝ)) + 4)
  let W : ℕ := ⌈max c_app c_W * (d : ℝ) * K ^ α_W⌉₊
  have hW_app : c_app * (d : ℝ) * K ^ α_W ≤ (W : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg d))
      (by positivity)).trans (Nat.le_ceil _)
  have hW_samp : c_W * (d : ℝ) * K ^ α_W ≤ (W : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg d))
      (by positivity)).trans (Nat.le_ceil _)
  obtain ⟨Ψ, hΨ_in, hΨ_err⟩ := happ hK1 hW_app le_rfl zero_lt_one
  obtain ⟨κ_ext, R, _, Φ_ext, _, _, _, _, hΦ_eq, _, _, hΦ_cont⟩ :=
    exists_lipschitz_cube_extension hreg ⟨κ₀, hκ0_mem⟩
  let Φ_raw_ext : (Fin (d + d + 1) → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ Φ_ext (encodeRaw (quadraticFamily d).horizon κ_ext R x)
  have hΦ_raw_meas : Measurable Φ_raw_ext :=
    (hΦ_cont.comp (continuous_encodeRaw (quadraticFamily d).horizon κ_ext R)).measurable
  refine ⟨hreg, ⟨h0_mem, hκ0_mem, hx0_mem⟩, ⟨inferInstance, hdirac_null⟩, ⟨C_lip, hC_lip, hjlip⟩,
    c_app, hc_app, C_app, hC_app, B, hB, c_W, hc_W, C_tilde, hC_tilde, W, hW_app, hW_samp,
    ⟨Ψ, hΨ_in, hΨ_err⟩, fun ρ _ hρ {ε_opt} hε_opt ↦ ?_⟩
  obtain ⟨Ψ_hat, hΨ_meas, hΨ_erm⟩ :=
    exists_measurable_approxERM (d := d + d + 1) (m := d) (W := W) (L := L) (n := 2)
      (by linarith : 0 ≤ K) hε_opt hΦ_raw_meas
  have hae_meas : AEStronglyMeasurable
      (fun p : (Fin 2 → (Fin (d + d + 1) → ℝ)) × (Fin (d + d + 1) → ℝ) ↦ (Ψ_hat p.1).eval p.2)
      ((Measure.pi fun _ : Fin 2 ↦ ρ).prod ρ) := hΨ_meas.aestronglyMeasurable
  have hdom_pi : ∀ᵐ S ∂Measure.pi (fun _ : Fin 2 ↦ ρ), ∀ i : Fin 2,
      S i ∈ flowMapDomainSet (quadraticFamily d) :=
    ae_all_iff.mpr fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ ρ) i).quasiMeasurePreserving.ae
        (ae_iff.mpr hρ)
  have herm_raw : ∀ᵐ S ∂Measure.pi (fun _ : Fin 2 ↦ ρ),
      IsApproxERM W K ε_opt (fun i ↦ (S i, (quadraticFamily d).flowMapRaw (S i))) (Ψ_hat S) := by
    filter_upwards [hdom_pi] with S hS
    have heq : (fun i : Fin 2 ↦ (S i, (quadraticFamily d).flowMapRaw (S i))) =
        fun i : Fin 2 ↦ (S i, Φ_raw_ext (S i)) :=
      funext fun i ↦ congrArg (S i, ·) (hΦ_eq (S i) (hS i)).symm
    rw [heq]; exact hΨ_erm S
  have hrisk := hsamp (n := 2) le_rfl (by linarith : 1 * _ ≤ K) (by linarith : K ≤ 1 * _)
    hW_samp ρ hρ hε_opt.le hae_meas herm_raw
  exact ⟨Ψ_hat, hae_meas, herm_raw, hrisk⟩

end Papers.arxiv_2602_13169
