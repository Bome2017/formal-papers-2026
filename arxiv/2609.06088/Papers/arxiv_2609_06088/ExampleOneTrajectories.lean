module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Nang Thieu, "Dynamical Systems and Nonconvex Quadratic Programs", arXiv:2609.06088
(2026-09-05), https://arxiv.org/abs/2609.06088. Original paper copyright (c) 2026 Nguyen Nang
Thieu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_06088.ExampleOne

/-!
# Example 1: Exact Closed-Form Trajectories Across All Three Regimes

Formalization of the three trajectory regimes (Cases 1, 2, and 3) and their asymptotic limits in
Section 4.1 (`\ref{ex:1}`) of Nguyen Nang Thieu's *Dynamical Systems and Nonconvex Quadratic
Programs* (`arXiv:2609.06088`, 2026-09-05).

## Main declarations

* `Papers.arxiv_2609_06088.ex1_case3_two_le_rho`: $\gamma x_1^0 \ge |\beta x_2^0|$ with
  $x_1^0 > 0$ implies $\rho \ge 2$.
* `Papers.arxiv_2609_06088.ex1Trajectory_case1`: Case 1 (`\eqref{eq:sol_formula_1}`),
  exponential radial decay to $(0, 0) \in C_*$.
* `Papers.arxiv_2609_06088.ex1Trajectory_case2_nonneg`,
  `Papers.arxiv_2609_06088.ex1Trajectory_case2_neg`: Case 2 (`\eqref{eq:ex_sol1}`,
  `\eqref{eq:ex_sol1_p2}`), convergence to $(\mu_1, \mu_1) \in E_+$ or
  $(\mu_2, -\mu_2) \in E_-$.
* `Papers.arxiv_2609_06088.ex1Trajectory_case3_zero`,
  `Papers.arxiv_2609_06088.ex1Trajectory_case3_pos`,
  `Papers.arxiv_2609_06088.ex1Trajectory_case3_neg`: Case 3 (`\eqref{eq:ex_sol2}`),
  convergence to $(0, 0)$, $(c_1, c_1) \in E_+$, or $(c_1, -c_1) \in E_-$.

## Source correspondence

* `Thieu_p3_260828_arxiv.tex` (`arXiv:2609.06088`, 2026-09-05),
  Section 4.1, Example `\ref{ex:1}` (`\eqref{eq:ode_start}`, `\eqref{eq:sol_formula_1}`,
  `\eqref{eq:ex_sol1}`, `\eqref{eq:ex_sol1_p2}`, `\eqref{eq:ex_sol2}`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2609_06088

section ExampleOneTrajectories

/-- In Case 3 with $x_1^0 > 0$, $\gamma x_1^0 \ge |\beta x_2^0|$ forces $\rho \ge 2$
(i.e. $\gamma \ge 0$). -/
lemma ex1_case3_two_le_rho {ρ : ℝ} (hρ : 0 < ρ) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx0_0 : 0 < x₀ 0) (hcase : |(1 + 2 / ρ) * x₀ 1| ≤ (1 - 2 / ρ) * x₀ 0) :
    2 ≤ ρ := by
  have hnn : 0 ≤ (1 - 2 / ρ) * x₀ 0 := le_trans (abs_nonneg _) hcase
  have hgam : 0 ≤ 1 - 2 / ρ := nonneg_of_mul_nonneg_left hnn hx0_0
  have hle : 2 / ρ ≤ 1 := by linarith
  exact (div_le_one hρ).mp hle

/-- **Example 1, Case 1** (`\eqref{eq:sol_formula_1}`): when $\gamma x_1^0 \le -|\beta x_2^0|$,
the unique trajectory is $x(t) = e^{-t/\eta} x^0$ for $t \ge 0$, and $\lim_{t\to+\infty} x(t) = 0$.
-/
theorem ex1Trajectory_case1 {η ρ : ℝ} (hη : 0 < η) (_hρ : 0 < ρ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ iqpFeasible ex1A ex1b)
    (hcase : (1 - 2 / ρ) * x₀ 0 ≤ -|(1 + 2 / ρ) * x₀ 1|) :
    (∀ t ≥ (0 : ℝ),
      iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀ t =
        Real.exp (-t / η) • x₀) ∧
    (∀ t ≥ (0 : ℝ),
      iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀ t ∈ iqpFeasible ex1A ex1b) ∧
    Tendsto (iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀) atTop (𝓝 0) := by
  let γ : ℝ := 1 - 2 / ρ
  have hcont : ContinuousOn (fun t ↦ Real.exp (-t / η) • x₀) (Set.Ici 0) :=
    ((Real.continuous_exp.comp (continuous_id.neg.div_const η)).smul continuous_const).continuousOn
  have h0 : Real.exp (-0 / η) • x₀ = x₀ := by simp
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun t ↦ Real.exp (-t / η) • x₀)
        (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (Real.exp (-t / η) • x₀))
        (Set.Ici 0) t := fun t _ ↦ by
    have hexp : 0 ≤ Real.exp (-t / η) := (Real.exp_pos _).le
    have hle : (1 - 2 / ρ) * (Real.exp (-t / η) • x₀) 0 ≤
        -|(1 + 2 / ρ) * (Real.exp (-t / η) • x₀) 1| := by
      have h0e : (1 - 2 / ρ) * (Real.exp (-t / η) • x₀) 0 =
          Real.exp (-t / η) * ((1 - 2 / ρ) * x₀ 0) := by
        simp [PiLp.smul_apply, smul_eq_mul]; ring
      have h1e : |(1 + 2 / ρ) * (Real.exp (-t / η) • x₀) 1| =
          Real.exp (-t / η) * |(1 + 2 / ρ) * x₀ 1| := by
        calc |(1 + 2 / ρ) * (Real.exp (-t / η) • x₀) 1|
            = |Real.exp (-t / η) * ((1 + 2 / ρ) * x₀ 1)| := by
              simp [PiLp.smul_apply, smul_eq_mul]; ring_nf
          _ = Real.exp (-t / η) * |(1 + 2 / ρ) * x₀ 1| := by rw [abs_mul, abs_of_nonneg hexp]
      rw [h0e, h1e]; nlinarith
    have hz := ex1Proj_z_le_neg hle
    have hflow0 : (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ
        (Real.exp (-t / η) • x₀)) 0 = -(x₀ 0 / η) * Real.exp (-t / η) := by
      rw [(ex1_flow_coords _).1, hz]
      simp only [PiLp.zero_apply, zero_sub, PiLp.smul_apply, smul_eq_mul]; ring
    have hflow1 : (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ
        (Real.exp (-t / η) • x₀)) 1 = -(x₀ 1 / η) * Real.exp (-t / η) := by
      rw [(ex1_flow_coords _).2, hz]
      simp only [PiLp.zero_apply, zero_sub, PiLp.smul_apply, smul_eq_mul]; ring
    have hgoal : iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ
        (Real.exp (-t / η) • x₀) =
        WithLp.toLp 2 ![-(x₀ 0 / η) * Real.exp (-t / η), -(x₀ 1 / η) * Real.exp (-t / η)] := by
      ext i; fin_cases i <;> [exact hflow0; exact hflow1]
    rw [hgoal]
    exact hasDerivWithinAt_fin2
      (g₀ := fun s ↦ 0 + x₀ 0 * Real.exp (-s / η))
      (g₁ := fun s ↦ 0 + x₀ 1 * Real.exp (-s / η))
      (fun s ↦ by simp [mul_comm]) (fun s ↦ by simp [mul_comm])
      (hasDerivWithinAt_exp_neg η 0 (x₀ 0) t) (hasDerivWithinAt_exp_neg η 0 (x₀ 1) t)
  obtain ⟨hsol_eq, hfeas⟩ := ex1_unique_and_invariant hη hx₀ hcont h0 hderiv
  have heq : ∀ t ∈ Set.Ici (0 : ℝ), _ = _ := fun t ht ↦ (hsol_eq t ht).symm
  refine ⟨fun t ht ↦ (heq t ht).symm, hfeas, ?_⟩
  have hlim0 : Tendsto (fun t : ℝ ↦ (Real.exp (-t / η) • x₀) 0) atTop (𝓝 0) :=
    (tendsto_c_add_exp_neg hη 0 (x₀ 0) 0).congr fun t ↦ by simp [mul_comm]
  have hlim1 : Tendsto (fun t : ℝ ↦ (Real.exp (-t / η) • x₀) 1) atTop (𝓝 0) :=
    (tendsto_c_add_exp_neg hη 0 (x₀ 1) 0).congr fun t ↦ by simp [mul_comm]
  have hγ_lim : Tendsto (fun t ↦ Real.exp (-t / η) • x₀) atTop (𝓝 0) := by
    have h0_eq : WithLp.toLp 2 ![(0 : ℝ), 0] = 0 := by ext i; fin_cases i <;> rfl
    rw [← h0_eq]
    exact tendsto_fin2_of_coords hlim0 hlim1
  exact hγ_lim.congr' (eventually_atTop.mpr ⟨0, heq⟩)

/-- **Example 1, Case 2 ($x_2^0 \ge 0$)** (`\eqref{eq:ex_sol1}`): when $|\gamma x_1^0| < |\beta
x_2^0|$
with $x_2^0 \ge 0$, letting $\mu_1 = \frac{\gamma x_1^0 + \beta x_2^0}{2}$, the unique trajectory
is $x_1(t) = \mu_1 + \frac{\beta(x_1^0 - x_2^0)}{2}e^{-t/\eta}$,
$x_2(t) = \mu_1 - \frac{\gamma(x_1^0 - x_2^0)}{2}e^{-t/\eta}$, and converges to
$(\mu_1, \mu_1) \in E_+ \subseteq C_*$. -/
theorem ex1Trajectory_case2_nonneg {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ iqpFeasible ex1A ex1b) (hx0_1 : 0 ≤ x₀ 1)
    (hcase : |(1 - 2 / ρ) * x₀ 0| < |(1 + 2 / ρ) * x₀ 1|) :
    let gam : ℝ := 1 - 2 / ρ
    let bet : ℝ := 1 + 2 / ρ
    let mu1 : ℝ := (gam * x₀ 0 + bet * x₀ 1) / 2
    let sol : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2
      ![mu1 + (bet * (x₀ 0 - x₀ 1) / 2) * Real.exp (-t / η),
        mu1 - (gam * (x₀ 0 - x₀ 1) / 2) * Real.exp (-t / η)]
    (∀ t ≥ (0 : ℝ),
      iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀ t = sol t) ∧
    (∀ t ≥ (0 : ℝ),
      iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀ t ∈ iqpFeasible ex1A ex1b) ∧
    WithLp.toLp 2 ![mu1, mu1] ∈ ex1EPlus ∧
    WithLp.toLp 2 ![mu1, mu1] ∈ iqpKKTSet ex1Q ex1q ex1A ex1b ∧
    Tendsto (iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀) atTop
      (𝓝 (WithLp.toLp 2 ![mu1, mu1])) := by
  dsimp only
  set gam : ℝ := 1 - 2 / ρ
  set bet : ℝ := 1 + 2 / ρ
  set mu1 : ℝ := (gam * x₀ 0 + bet * x₀ 1) / 2
  let sol : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2
    ![mu1 + (bet * (x₀ 0 - x₀ 1) / 2) * Real.exp (-t / η),
      mu1 - (gam * (x₀ 0 - x₀ 1) / 2) * Real.exp (-t / η)]
  have hbet_pos : 0 < bet := by dsimp [bet]; positivity
  have hcase' : |gam * x₀ 0| < bet * x₀ 1 := by
    rwa [abs_of_nonneg (mul_nonneg hbet_pos.le hx0_1)] at hcase
  have hbet_gt_abs : |gam| < bet := by
    dsimp [gam, bet]; rw [abs_lt]; constructor <;> linarith [div_pos (by norm_num : (0 : ℝ) < 2) hρ]
  have hmu1_pos : 0 < mu1 := by
    have hlt := (abs_lt.mp hcase').1; dsimp [mu1, gam, bet]; linarith
  have hcont : ContinuousOn sol (Set.Ici 0) := continuousOn_Ici_of_coords
    (continuousOn_Ici_zero_exp_neg η mu1 (bet * (x₀ 0 - x₀ 1) / 2))
    ((continuousOn_Ici_zero_exp_neg η mu1 (-(gam * (x₀ 0 - x₀ 1) / 2))).congr
      fun t _ ↦ by change mu1 + _ = _; ring)
  have h0 : sol 0 = x₀ := by
    ext i; fin_cases i
    · change mu1 + (bet * (x₀ 0 - x₀ 1) / 2) * Real.exp (-0 / η) = x₀ 0
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]; dsimp [mu1, gam, bet]; ring
    · change mu1 - (gam * (x₀ 0 - x₀ 1) / 2) * Real.exp (-0 / η) = x₀ 1
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]; dsimp [mu1, gam, bet]; ring
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt sol (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t))
        (Set.Ici 0) t := fun t ht ↦ by
    set θ : ℝ := Real.exp (-t / η)
    have hθ_pos : 0 < θ := Real.exp_pos _
    have hθ_le : θ ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hη.le)
    have hs0 : (sol t) 0 = (1 - θ) * mu1 + θ * x₀ 0 := by
      change mu1 + (bet * (x₀ 0 - x₀ 1) / 2) * θ = _; dsimp [mu1, gam, bet]; ring
    have hs1 : (sol t) 1 = (1 - θ) * mu1 + θ * x₀ 1 := by
      change mu1 - (gam * (x₀ 0 - x₀ 1) / 2) * θ = _; dsimp [mu1, gam, bet]; ring
    have hgap : |gam * (sol t) 0| < bet * (sol t) 1 := by
      have h1 : |gam * (sol t) 0| ≤ (1 - θ) * |gam * mu1| + θ * |gam * x₀ 0| := by
        have hlin : gam * (sol t) 0 = (1 - θ) * (gam * mu1) + θ * (gam * x₀ 0) := by
          rw [hs0]; ring
        rw [hlin]
        calc |(1 - θ) * (gam * mu1) + θ * (gam * x₀ 0)|
            ≤ |(1 - θ) * (gam * mu1)| + |θ * (gam * x₀ 0)| := abs_add_le _ _
          _ = (1 - θ) * |gam * mu1| + θ * |gam * x₀ 0| := by
              rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ_le),
                abs_mul (θ : ℝ), abs_of_nonneg hθ_pos.le]
      have h2 : bet * (sol t) 1 = (1 - θ) * (bet * mu1) + θ * (bet * x₀ 1) := by rw [hs1]; ring
      have hmu_ineq : |gam * mu1| < bet * mu1 := by
        rw [abs_mul, abs_of_pos hmu1_pos]; exact mul_lt_mul_of_pos_right hbet_gt_abs hmu1_pos
      nlinarith [hcase']
    have hproj := ex1Proj_z_mid_pos (x := sol t) hgap
    have hflow0 : (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t)) 0 =
        -((bet * (x₀ 0 - x₀ 1) / 2) / η) * θ := by
      rw [(ex1_flow_coords (sol t)).1, hproj]
      change η⁻¹ * ((gam * (sol t) 0 + bet * (sol t) 1) / 2 - (sol t) 0) = _
      rw [hs0, hs1]; dsimp [mu1, gam, bet]; field_simp [hη.ne']; ring
    have hflow1 : (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t)) 1 =
        -(-(gam * (x₀ 0 - x₀ 1) / 2) / η) * θ := by
      rw [(ex1_flow_coords (sol t)).2, hproj]
      change η⁻¹ * ((gam * (sol t) 0 + bet * (sol t) 1) / 2 - (sol t) 1) = _
      rw [hs0, hs1]; dsimp [mu1, gam, bet]; field_simp [hη.ne']; ring
    have hgoal : iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t) =
        WithLp.toLp 2 ![-(bet * (x₀ 0 - x₀ 1) / 2 / η) * θ,
          -(-(gam * (x₀ 0 - x₀ 1) / 2) / η) * θ] := by
      ext i; fin_cases i <;> [exact hflow0; exact hflow1]
    rw [hgoal]
    exact hasDerivWithinAt_fin2
      (g₀ := fun s ↦ mu1 + (bet * (x₀ 0 - x₀ 1) / 2) * Real.exp (-s / η))
      (g₁ := fun s ↦ mu1 + (-(gam * (x₀ 0 - x₀ 1) / 2)) * Real.exp (-s / η))
      (fun _ ↦ rfl)
      (fun s ↦ by change mu1 - (gam * (x₀ 0 - x₀ 1) / 2) * Real.exp (-s / η) = _; ring)
      (hasDerivWithinAt_exp_neg η mu1 (bet * (x₀ 0 - x₀ 1) / 2) t)
      (hasDerivWithinAt_exp_neg η mu1 (-(gam * (x₀ 0 - x₀ 1) / 2)) t)
  obtain ⟨hsol_eq, hfeas⟩ := ex1_unique_and_invariant hη hx₀ hcont h0 hderiv
  have heq : ∀ t ∈ Set.Ici (0 : ℝ), _ = _ := fun t ht ↦ (hsol_eq t ht).symm
  have hlim_mem : WithLp.toLp 2 ![mu1, mu1] ∈ ex1EPlus := ⟨hmu1_pos.le, rfl⟩
  have hlim_kkt : WithLp.toLp 2 ![mu1, mu1] ∈ iqpKKTSet ex1Q ex1q ex1A ex1b := by
    rw [ex1KKTSet_eq]; exact Or.inl hlim_mem
  refine ⟨fun t ht ↦ (heq t ht).symm, hfeas, hlim_mem, hlim_kkt, ?_⟩
  have hlim0 : Tendsto (fun t : ℝ ↦ (sol t) 0) atTop (𝓝 mu1) :=
    tendsto_c_add_exp_neg hη mu1 (bet * (x₀ 0 - x₀ 1) / 2) 0 |>.congr fun t ↦ by simp [sol]
  have hlim1 : Tendsto (fun t : ℝ ↦ (sol t) 1) atTop (𝓝 mu1) :=
    (tendsto_c_add_exp_neg hη mu1 (-(gam * (x₀ 0 - x₀ 1) / 2)) 0).congr fun t ↦ by
      change mu1 + _ = sol t 1; simp [sol, sub_eq_add_neg, neg_mul]
  exact (tendsto_fin2_of_coords hlim0 hlim1).congr' (eventually_atTop.mpr ⟨0, heq⟩)

/-- **Example 1, Case 2 ($x_2^0 < 0$)** (`\eqref{eq:ex_sol1_p2}`): when
$|\gamma x_1^0| < |\beta x_2^0|$ with $x_2^0 < 0$, letting
$\mu_2 = \frac{\gamma x_1^0 - \beta x_2^0}{2}$, the unique trajectory is
$x_1(t) = \mu_2 + (x_1^0 - \mu_2)e^{-t/\eta}$,
$x_2(t) = -\mu_2 + (x_2^0 + \mu_2)e^{-t/\eta}$, and converges to
$(\mu_2, -\mu_2) \in E_- \subseteq C_*$. -/
theorem ex1Trajectory_case2_neg {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ iqpFeasible ex1A ex1b) (hx0_1 : x₀ 1 < 0)
    (hcase : |(1 - 2 / ρ) * x₀ 0| < |(1 + 2 / ρ) * x₀ 1|) :
    let gam : ℝ := 1 - 2 / ρ
    let bet : ℝ := 1 + 2 / ρ
    let mu2 : ℝ := (gam * x₀ 0 - bet * x₀ 1) / 2
    let sol : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2
      ![mu2 + (x₀ 0 - mu2) * Real.exp (-t / η),
        -mu2 + (x₀ 1 + mu2) * Real.exp (-t / η)]
    (∀ t ≥ (0 : ℝ),
      iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀ t = sol t) ∧
    (∀ t ≥ (0 : ℝ),
      iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀ t ∈ iqpFeasible ex1A ex1b) ∧
    WithLp.toLp 2 ![mu2, -mu2] ∈ ex1EMinus ∧
    WithLp.toLp 2 ![mu2, -mu2] ∈ iqpKKTSet ex1Q ex1q ex1A ex1b ∧
    Tendsto (iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀) atTop
      (𝓝 (WithLp.toLp 2 ![mu2, -mu2])) := by
  dsimp only
  set gam : ℝ := 1 - 2 / ρ
  set bet : ℝ := 1 + 2 / ρ
  set mu2 : ℝ := (gam * x₀ 0 - bet * x₀ 1) / 2
  let sol : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2
    ![mu2 + (x₀ 0 - mu2) * Real.exp (-t / η), -mu2 + (x₀ 1 + mu2) * Real.exp (-t / η)]
  have hbet_pos : 0 < bet := by dsimp [bet]; positivity
  have hcase' : |gam * x₀ 0| < -bet * x₀ 1 := by
    rw [abs_of_neg (mul_neg_of_pos_of_neg hbet_pos hx0_1)] at hcase
    simpa [neg_mul] using hcase
  have hbet_gt_abs : |gam| < bet := by
    dsimp [gam, bet]; rw [abs_lt]; constructor <;> linarith [div_pos (by norm_num : (0 : ℝ) < 2) hρ]
  have hmu2_pos : 0 < mu2 := by
    have hlt := (abs_lt.mp hcase').1; dsimp [mu2, gam, bet]; linarith
  have hcont : ContinuousOn sol (Set.Ici 0) := continuousOn_Ici_of_coords
    (continuousOn_Ici_zero_exp_neg η mu2 (x₀ 0 - mu2))
    (continuousOn_Ici_zero_exp_neg η (-mu2) (x₀ 1 + mu2))
  have h0 : sol 0 = x₀ := by
    ext i; fin_cases i
    · change mu2 + (x₀ 0 - mu2) * Real.exp (-0 / η) = x₀ 0
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]; ring
    · change -mu2 + (x₀ 1 + mu2) * Real.exp (-0 / η) = x₀ 1
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]; ring
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt sol (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t))
        (Set.Ici 0) t := fun t ht ↦ by
    set θ : ℝ := Real.exp (-t / η)
    have hθ_pos : 0 < θ := Real.exp_pos _
    have hθ_le : θ ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hη.le)
    have hs0 : (sol t) 0 = (1 - θ) * mu2 + θ * x₀ 0 := by
      change mu2 + (x₀ 0 - mu2) * θ = _; ring
    have hs1 : (sol t) 1 = -(1 - θ) * mu2 + θ * x₀ 1 := by
      change -mu2 + (x₀ 1 + mu2) * θ = _; ring
    have hgap : |gam * (sol t) 0| < -bet * (sol t) 1 := by
      have h1 : |gam * (sol t) 0| ≤ (1 - θ) * |gam * mu2| + θ * |gam * x₀ 0| := by
        have hlin : gam * (sol t) 0 = (1 - θ) * (gam * mu2) + θ * (gam * x₀ 0) := by
          rw [hs0]; ring
        rw [hlin]
        calc |(1 - θ) * (gam * mu2) + θ * (gam * x₀ 0)|
            ≤ |(1 - θ) * (gam * mu2)| + |θ * (gam * x₀ 0)| := abs_add_le _ _
          _ = (1 - θ) * |gam * mu2| + θ * |gam * x₀ 0| := by
              rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ_le),
                abs_mul (θ : ℝ), abs_of_nonneg hθ_pos.le]
      have h2 : -bet * (sol t) 1 = (1 - θ) * (bet * mu2) + θ * (-bet * x₀ 1) := by
        rw [hs1]; ring
      have hmu_ineq : |gam * mu2| < bet * mu2 := by
        rw [abs_mul, abs_of_pos hmu2_pos]; exact mul_lt_mul_of_pos_right hbet_gt_abs hmu2_pos
      nlinarith [hcase']
    have hproj := ex1Proj_z_mid_neg (x := sol t) hgap
    have hflow0 : (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t)) 0 =
        -((x₀ 0 - mu2) / η) * θ := by
      rw [(ex1_flow_coords (sol t)).1, hproj]
      change η⁻¹ * ((gam * (sol t) 0 - bet * (sol t) 1) / 2 - (sol t) 0) = _
      rw [hs0, hs1]; dsimp [mu2, gam, bet]; field_simp [hη.ne']; ring
    have hflow1 : (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t)) 1 =
        -((x₀ 1 + mu2) / η) * θ := by
      rw [(ex1_flow_coords (sol t)).2, hproj]
      change η⁻¹ * (-((gam * (sol t) 0 - bet * (sol t) 1) / 2) - (sol t) 1) = _
      rw [hs0, hs1]; dsimp [mu2, gam, bet]; field_simp [hη.ne']; ring
    have hgoal : iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t) =
        WithLp.toLp 2 ![-((x₀ 0 - mu2) / η) * θ, -((x₀ 1 + mu2) / η) * θ] := by
      ext i; fin_cases i <;> [exact hflow0; exact hflow1]
    rw [hgoal]
    exact hasDerivWithinAt_fin2
      (g₀ := fun s ↦ mu2 + (x₀ 0 - mu2) * Real.exp (-s / η))
      (g₁ := fun s ↦ -mu2 + (x₀ 1 + mu2) * Real.exp (-s / η))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (hasDerivWithinAt_exp_neg η mu2 (x₀ 0 - mu2) t)
      (hasDerivWithinAt_exp_neg η (-mu2) (x₀ 1 + mu2) t)
  obtain ⟨hsol_eq, hfeas⟩ := ex1_unique_and_invariant hη hx₀ hcont h0 hderiv
  have heq : ∀ t ∈ Set.Ici (0 : ℝ), _ = _ := fun t ht ↦ (hsol_eq t ht).symm
  have hlim_mem : WithLp.toLp 2 ![mu2, -mu2] ∈ ex1EMinus := ⟨hmu2_pos.le, by simp⟩
  have hlim_kkt : WithLp.toLp 2 ![mu2, -mu2] ∈ iqpKKTSet ex1Q ex1q ex1A ex1b := by
    rw [ex1KKTSet_eq]; exact Or.inr hlim_mem
  refine ⟨fun t ht ↦ (heq t ht).symm, hfeas, hlim_mem, hlim_kkt, ?_⟩
  have hlim0 : Tendsto (fun t : ℝ ↦ (sol t) 0) atTop (𝓝 mu2) :=
    (tendsto_c_add_exp_neg hη mu2 (x₀ 0 - mu2) 0).congr fun t ↦ by simp [sol]
  have hlim1 : Tendsto (fun t : ℝ ↦ (sol t) 1) atTop (𝓝 (-mu2)) :=
    (tendsto_c_add_exp_neg hη (-mu2) (x₀ 1 + mu2) 0).congr fun t ↦ by simp [sol]
  exact (tendsto_fin2_of_coords hlim0 hlim1).congr' (eventually_atTop.mpr ⟨0, heq⟩)

private lemma hasDerivWithinAt_piecewise_Ici {T η : ℝ} {c₀ c₁ a₁ r : ℝ}
    (hval : c₀ * Real.exp (r * T / η) = c₁ + a₁)
    (hderiv_eq : (c₀ * r / η) * Real.exp (r * T / η) = -(a₁ / η)) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt
        (fun s : ℝ ↦ if s ≤ T then c₀ * Real.exp (r * s / η)
          else c₁ + a₁ * Real.exp (-(s - T) / η))
        (if t ≤ T then (c₀ * r / η) * Real.exp (r * t / η)
          else -(a₁ / η) * Real.exp (-(t - T) / η))
        (Set.Ici 0) t := by
  let g : ℝ → ℝ := fun s ↦ if s ≤ T then c₀ * Real.exp (r * s / η)
    else c₁ + a₁ * Real.exp (-(s - T) / η)
  let f₁ : ℝ → ℝ := fun s ↦ c₀ * Real.exp (r * s / η)
  let f₂ : ℝ → ℝ := fun s ↦ c₁ + a₁ * Real.exp (-(s - T) / η)
  have hf₁ : ∀ s : ℝ, HasDerivAt f₁ ((c₀ * r / η) * Real.exp (r * s / η)) s := fun s ↦ by
    have h1 : HasDerivAt (fun τ ↦ r * τ / η) (r / η) s := by
      simpa using ((hasDerivAt_id s).const_mul r).div_const η
    exact (h1.exp.const_mul c₀).congr_deriv (by ring)
  have hf₂ : ∀ s : ℝ, HasDerivAt f₂ (-(a₁ / η) * Real.exp (-(s - T) / η)) s := fun s ↦ by
    have h1 : HasDerivAt (fun τ ↦ -(τ - T) / η) (-1 / η) s := by
      simpa using ((hasDerivAt_id s).sub_const T).neg.div_const η
    exact ((h1.exp.const_mul a₁).const_add c₁).congr_deriv (by ring)
  intro t _
  rcases lt_trichotomy t T with hlt | rfl | hgt
  · have hev : g =ᶠ[𝓝 t] f₁ := by
      filter_upwards [eventually_le_nhds hlt] with s hs
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hs).elim
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hlt.le).elim]
    exact ((hf₁ t).congr_of_eventuallyEq hev).hasDerivWithinAt
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot le_rfl).elim]
    have hleft : HasDerivWithinAt g ((c₀ * r / η) * Real.exp (r * t / η)) (Set.Iic t) t :=
      (hf₁ t).hasDerivWithinAt.congr
        (fun s hs ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot hs).elim)
        (ite_eq_left_iff.mpr fun hnot ↦ (hnot le_rfl).elim)
    have hright : HasDerivWithinAt g ((c₀ * r / η) * Real.exp (r * t / η)) (Set.Ici t) t := by
      have ht0 : -(t - t) / η = 0 := by simp
      have h2 : HasDerivWithinAt f₂ ((c₀ * r / η) * Real.exp (r * t / η)) (Set.Ici t) t := by
        simpa [ht0, hderiv_eq] using (hf₂ t).hasDerivWithinAt
      refine h2.congr (fun s hs ↦ ?_) ?_
      · rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hgt_s
        · simp [g, f₂, hval]
        · exact ite_eq_right_iff.mpr fun hle ↦ (hle.not_gt hgt_s).elim
      · simp [g, f₂, hval]
    have hunion : HasDerivWithinAt g ((c₀ * r / η) * Real.exp (r * t / η)) Set.univ t := by
      simpa [Set.Iic_union_Ici] using hleft.union hright
    exact hunion.mono (Set.subset_univ _)
  · have hev : g =ᶠ[𝓝 t] f₂ := by
      filter_upwards [eventually_gt_nhds hgt] with s hs
      exact ite_eq_right_iff.mpr fun hle ↦ (hle.not_gt hs).elim
    rw [ite_eq_right_iff.mpr fun hle ↦ (hle.not_gt hgt).elim]
    exact ((hf₂ t).congr_of_eventuallyEq hev).hasDerivWithinAt

/-- **Example 1, Case 3 ($\sigma_0 = 0$)** (`\ref{ex:1}`): when $\gamma x_1^0 \ge 0$ and
$x_2^0 = 0$ with $x_1^0 \ge 0$ (and $\rho \ge 2$), the unique trajectory is
$x(t) = (x_1^0 e^{(\gamma - 1)t / \eta}, 0)$ for $t \ge 0$, converging to $(0, 0) \in C_*$. -/
theorem ex1Trajectory_case3_zero {η ρ : ℝ} (hη : 0 < η) (hρ2 : 2 ≤ ρ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx0_0 : 0 ≤ x₀ 0) (hx0_1 : x₀ 1 = 0) :
    (∀ t ≥ (0 : ℝ),
      iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀ t =
        WithLp.toLp 2 ![x₀ 0 * Real.exp (((1 - 2 / ρ) - 1) * t / η), 0]) ∧
    Tendsto (iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀) atTop (𝓝 0) := by
  have hρ : 0 < ρ := by linarith
  set gam : ℝ := 1 - 2 / ρ
  have hgam_nn : 0 ≤ gam := by
    have hle : 2 / ρ ≤ 1 := (div_le_one hρ).mpr hρ2; dsimp [gam]; linarith
  have hgam_lt1 : gam < 1 := by
    have hpos : 0 < 2 / ρ := div_pos (by norm_num) hρ; dsimp [gam]; linarith
  let sol : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![x₀ 0 * Real.exp ((gam - 1) * t / η), 0]
  have hcont : ContinuousOn sol (Set.Ici 0) := continuousOn_Ici_of_coords
    (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).div_const η))).continuousOn
    continuous_const.continuousOn
  have h0 : sol 0 = x₀ := by
    ext i; fin_cases i
    · change x₀ 0 * Real.exp ((gam - 1) * 0 / η) = x₀ 0; simp
    · change (0 : ℝ) = x₀ 1; exact hx0_1.symm
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt sol (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t))
        (Set.Ici 0) t := fun t _ ↦ by
    have hs0_nn : 0 ≤ (sol t) 0 := mul_nonneg hx0_0 (Real.exp_pos _).le
    have hs1 : (sol t) 1 = 0 := rfl
    have hproj := ex1Proj_z_ge (ρ := ρ) (x := sol t) (by
      rw [hs1, mul_zero, abs_zero]; exact mul_nonneg hgam_nn hs0_nn)
    have hflow0 : (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t)) 0 =
        (x₀ 0 * (gam - 1) / η) * Real.exp ((gam - 1) * t / η) := by
      rw [(ex1_flow_coords (sol t)).1, hproj]
      change η⁻¹ * (gam * (x₀ 0 * Real.exp ((gam - 1) * t / η)) -
        x₀ 0 * Real.exp ((gam - 1) * t / η)) = _
      ring
    have hflow1 : (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t)) 1 = 0 := by
      rw [(ex1_flow_coords (sol t)).2, hproj]
      change η⁻¹ * ((1 + 2 / ρ) * (sol t) 1 - (sol t) 1) = 0
      rw [hs1]; ring
    have hgoal : iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t) =
        WithLp.toLp 2 ![(x₀ 0 * (gam - 1) / η) * Real.exp ((gam - 1) * t / η), 0] := by
      ext i; fin_cases i <;> [exact hflow0; exact hflow1]
    rw [hgoal]
    have hd0 : HasDerivWithinAt (fun s ↦ x₀ 0 * Real.exp ((gam - 1) * s / η))
        ((x₀ 0 * (gam - 1) / η) * Real.exp ((gam - 1) * t / η)) (Set.Ici 0) t := by
      have h1 : HasDerivAt (fun s ↦ (gam - 1) * s / η) ((gam - 1) / η) t := by
        simpa using ((hasDerivAt_id t).const_mul (gam - 1)).div_const η
      exact ((h1.exp.const_mul (x₀ 0)).congr_deriv (by ring)).hasDerivWithinAt
    exact hasDerivWithinAt_fin2 (fun _ ↦ rfl) (fun _ ↦ rfl) hd0 (hasDerivWithinAt_const t _ 0)
  have heq := eq_iqpTrajectory_of_hasDerivWithinAt_Ici ex1Q ex1q ex1A ex1b ex1Feasible_nonempty
    η ρ x₀ hcont h0 hderiv
  refine ⟨fun t ht ↦ (heq t ht).symm, ?_⟩
  have hlin : Tendsto (fun t : ℝ ↦ (gam - 1) * t / η) atTop atBot := by
    have hneg : (gam - 1) / η < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hgam_lt1) hη
    exact (Tendsto.const_mul_atTop_of_neg hneg tendsto_id).congr fun t ↦ by
      change ((gam - 1) / η) * t = (gam - 1) * t / η; ring
  have hlim0 : Tendsto (fun t : ℝ ↦ (sol t) 0) atTop (𝓝 0) :=
    (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin) :
      Tendsto (fun t : ℝ ↦ x₀ 0 * Real.exp ((gam - 1) * t / η)) atTop (𝓝 (x₀ 0 * 0))).congr
      (fun _ ↦ rfl) |>.trans (by rw [mul_zero])
  have hsol_lim : Tendsto sol atTop (𝓝 0) := by
    have h0_eq : WithLp.toLp 2 ![(0 : ℝ), 0] = 0 := by ext i; fin_cases i <;> rfl
    rw [← h0_eq]
    exact tendsto_fin2_of_coords hlim0 tendsto_const_nhds
  exact hsol_lim.congr' (eventually_atTop.mpr ⟨0, heq⟩)

private lemma ex1_switching_identity {η gam bet a0 a1 : ℝ} (hη : 0 < η) (hgam_pos : 0 < gam)
    (hbet_pos : 0 < bet) (hsub : 0 < bet - gam) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hcase : bet * a1 ≤ gam * a0) :
    let T := (η / (bet - gam)) * Real.log (gam * a0 / (bet * a1))
    0 ≤ T ∧
    (∀ t ≤ T, bet * a1 * Real.exp ((bet - gam) * t / η) ≤ gam * a0) ∧
    gam * (a0 * Real.exp ((gam - 1) * T / η)) = bet * (a1 * Real.exp ((bet - 1) * T / η)) := by
  dsimp only
  set T := (η / (bet - gam)) * Real.log (gam * a0 / (bet * a1))
  have hratio_ge : 1 ≤ gam * a0 / (bet * a1) :=
    (one_le_div (mul_pos hbet_pos ha1)).mpr hcase
  have hT_nn : 0 ≤ T := mul_nonneg (div_nonneg hη.le hsub.le) (Real.log_nonneg hratio_ge)
  have hT_arg : (bet - gam) * T / η = Real.log (gam * a0 / (bet * a1)) := by
    dsimp [T]; field_simp [hη.ne', hsub.ne']
  have hexp_T : Real.exp ((bet - gam) * T / η) = gam * a0 / (bet * a1) := by
    rw [hT_arg, Real.exp_log (div_pos (mul_pos hgam_pos ha0) (mul_pos hbet_pos ha1))]
  have hle : ∀ t ≤ T, bet * a1 * Real.exp ((bet - gam) * t / η) ≤ gam * a0 := fun t ht ↦ by
    have hexp_le : Real.exp ((bet - gam) * t / η) ≤ gam * a0 / (bet * a1) := by
      rw [← hexp_T]
      exact Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hsub.le) hη.le)
    calc bet * a1 * Real.exp ((bet - gam) * t / η)
        ≤ bet * a1 * (gam * a0 / (bet * a1)) :=
          mul_le_mul_of_nonneg_left hexp_le (mul_pos hbet_pos ha1).le
      _ = gam * a0 := by field_simp [hbet_pos.ne', ha1.ne']
  have hswitch : gam * (a0 * Real.exp ((gam - 1) * T / η)) =
      bet * (a1 * Real.exp ((bet - 1) * T / η)) := by
    have hsplit : Real.exp ((bet - 1) * T / η) =
        Real.exp ((gam - 1) * T / η) * Real.exp ((bet - gam) * T / η) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, hexp_T]
    field_simp [hbet_pos.ne', ha1.ne']
  exact ⟨hT_nn, hle, hswitch⟩

private lemma ex1_case3_switching {η ρ sgn : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hsgn : sgn = 1 ∨ sgn = -1) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx0_0 : 0 < x₀ 0) (ha1 : 0 < sgn * x₀ 1)
    (hcase : (1 + 2 / ρ) * (sgn * x₀ 1) ≤ (1 - 2 / ρ) * x₀ 0) :
    let gam : ℝ := 1 - 2 / ρ
    let bet : ℝ := 1 + 2 / ρ
    let T : ℝ := (η / (bet - gam)) * Real.log (gam * x₀ 0 / (bet * (sgn * x₀ 1)))
    let c1 : ℝ := gam * x₀ 0 * Real.exp ((gam - 1) * T / η)
    let c2 : ℝ := x₀ 0 * Real.exp ((gam - 1) * T / η) -
      (sgn * x₀ 1) * Real.exp ((bet - 1) * T / η)
    let sol : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t ≤ T then
        WithLp.toLp 2 ![x₀ 0 * Real.exp ((gam - 1) * t / η),
          x₀ 1 * Real.exp ((bet - 1) * t / η)]
      else
        WithLp.toLp 2 ![c1 + (bet * c2 / 2) * Real.exp (-(t - T) / η),
          sgn * (c1 - (gam * c2 / 2) * Real.exp (-(t - T) / η))]
    0 ≤ T ∧ 0 < c1 ∧
    (∀ t ≥ (0 : ℝ),
      iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀ t = sol t) ∧
    Tendsto (iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀) atTop
      (𝓝 (WithLp.toLp 2 ![c1, sgn * c1])) := by
  dsimp only
  set gam : ℝ := 1 - 2 / ρ
  set bet : ℝ := 1 + 2 / ρ
  set a1 : ℝ := sgn * x₀ 1
  set T : ℝ := (η / (bet - gam)) * Real.log (gam * x₀ 0 / (bet * a1))
  set E0 : ℝ := Real.exp ((gam - 1) * T / η)
  set E1 : ℝ := Real.exp ((bet - 1) * T / η)
  set c1 : ℝ := gam * x₀ 0 * E0
  set c2 : ℝ := x₀ 0 * E0 - a1 * E1
  let sol : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    if t ≤ T then
      WithLp.toLp 2 ![x₀ 0 * Real.exp ((gam - 1) * t / η),
        x₀ 1 * Real.exp ((bet - 1) * t / η)]
    else
      WithLp.toLp 2 ![c1 + (bet * c2 / 2) * Real.exp (-(t - T) / η),
        sgn * (c1 - (gam * c2 / 2) * Real.exp (-(t - T) / η))]
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hx0_1_eq : sgn * a1 = x₀ 1 := by dsimp [a1]; linear_combination x₀ 1 * hsgn_sq
  have hbet_pos : 0 < bet := by dsimp [bet]; positivity
  have hgam_pos : 0 < gam :=
    pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hbet_pos ha1) hcase) hx0_0.le
  have hsub_bg : 0 < bet - gam := by
    rw [show bet - gam = 4 / ρ by dsimp [gam, bet]; ring]; positivity
  have hsum_bg : gam + bet = 2 := by dsimp [gam, bet]; ring
  obtain ⟨hT_nn, hle_pre, hsw⟩ :=
    ex1_switching_identity hη hgam_pos hbet_pos hsub_bg hx0_0 ha1 hcase
  have hc1_pos : 0 < c1 := mul_pos (mul_pos hgam_pos hx0_0) (Real.exp_pos _)
  have hc1_eq : c1 = gam * x₀ 0 * E0 := rfl
  have hc2_eq : c2 = x₀ 0 * E0 - a1 * E1 := rfl
  have hsw' : gam * (x₀ 0 * E0) = bet * (a1 * E1) := hsw
  have hbg_c2 : bet * gam * c2 = (bet - gam) * c1 := by
    rw [hc1_eq, hc2_eq]; linear_combination gam * hsw'
  have hval0 : x₀ 0 * E0 = c1 + bet * c2 / 2 := by rw [hc1_eq, hc2_eq]; linarith [hsum_bg, hsw']
  have hval1 : x₀ 1 * E1 = sgn * c1 + -(sgn * (gam * c2 / 2)) := by
    have hbase : a1 * E1 = c1 - gam * c2 / 2 := by rw [hc1_eq, hc2_eq]; linarith [hsum_bg, hsw']
    calc x₀ 1 * E1 = sgn * (a1 * E1) := by rw [← mul_assoc, hx0_1_eq]
      _ = sgn * (c1 - gam * c2 / 2) := by rw [hbase]
      _ = sgn * c1 + -(sgn * (gam * c2 / 2)) := by ring
  have hder0 : (x₀ 0 * (gam - 1) / η) * E0 = -(bet * c2 / 2 / η) := by
    have hnum : x₀ 0 * (gam - 1) * E0 = -(bet * c2 / 2) := by
      rw [hc2_eq]; linarith [hsum_bg, hsw']
    calc (x₀ 0 * (gam - 1) / η) * E0 = (x₀ 0 * (gam - 1) * E0) / η := by ring
      _ = -(bet * c2 / 2) / η := by rw [hnum]
      _ = -(bet * c2 / 2 / η) := by ring
  have hder1 : (x₀ 1 * (bet - 1) / η) * E1 = -(-(sgn * (gam * c2 / 2)) / η) := by
    have hnum : a1 * (bet - 1) * E1 = gam * c2 / 2 := by rw [hc2_eq]; linarith [hsum_bg, hsw']
    calc (x₀ 1 * (bet - 1) / η) * E1 = sgn * (a1 * (bet - 1) * E1) / η := by
          rw [← hx0_1_eq]; ring
      _ = sgn * (gam * c2 / 2) / η := by rw [hnum]
      _ = -(-(sgn * (gam * c2 / 2)) / η) := by ring
  have hsol0 : ∀ t, (sol t) 0 = if t ≤ T then x₀ 0 * Real.exp ((gam - 1) * t / η)
      else c1 + (bet * c2 / 2) * Real.exp (-(t - T) / η) := fun t ↦ by
    dsimp [sol]; split_ifs <;> rfl
  have hsol1 : ∀ t, (sol t) 1 = if t ≤ T then x₀ 1 * Real.exp ((bet - 1) * t / η)
      else sgn * c1 + (-(sgn * (gam * c2 / 2))) * Real.exp (-(t - T) / η) := fun t ↦ by
    dsimp [sol]; split_ifs <;> simp [sub_eq_add_neg]; ring
  have hd0 := hasDerivWithinAt_piecewise_Ici hval0 hder0
  have hd1 := hasDerivWithinAt_piecewise_Ici hval1 hder1
  have hcont : ContinuousOn sol (Set.Ici 0) := continuousOn_Ici_of_coords
    (fun t ht ↦ (hd0 t ht).continuousWithinAt.congr (fun s _ ↦ hsol0 s) (hsol0 t))
    (fun t ht ↦ (hd1 t ht).continuousWithinAt.congr (fun s _ ↦ hsol1 s) (hsol1 t))
  have h0 : sol 0 = x₀ := by
    dsimp [sol]
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hT_nn).elim]
    ext i; fin_cases i <;> simp
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt sol (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t))
        (Set.Ici 0) t := fun t ht ↦ by
    by_cases htT : t ≤ T
    · have hs0_eq : (sol t) 0 = x₀ 0 * Real.exp ((gam - 1) * t / η) := by
        rw [hsol0, ite_eq_left_iff.mpr fun hnot ↦ (hnot htT).elim]
      have hs1_eq : (sol t) 1 = x₀ 1 * Real.exp ((bet - 1) * t / η) := by
        rw [hsol1, ite_eq_left_iff.mpr fun hnot ↦ (hnot htT).elim]
      have hs1_abs : |(sol t) 1| = a1 * Real.exp ((bet - 1) * t / η) := by
        have hmul : sgn * (sol t) 1 = a1 * Real.exp ((bet - 1) * t / η) := by
          rw [hs1_eq, ← mul_assoc, show sgn * x₀ 1 = a1 from rfl]
        have hpos_m : 0 < sgn * (sol t) 1 := by rw [hmul]; positivity
        rcases hsgn with rfl | rfl
        · rw [one_mul] at hpos_m hmul; rw [abs_of_pos hpos_m, hmul]
        · rw [abs_of_neg (by linarith)]; linarith
      have hge_branch : |bet * (sol t) 1| ≤ gam * (sol t) 0 := by
        rw [abs_mul, abs_of_pos hbet_pos, hs1_abs, hs0_eq]
        have hsplit : Real.exp ((bet - 1) * t / η) =
            Real.exp ((gam - 1) * t / η) * Real.exp ((bet - gam) * t / η) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit]
        nlinarith [hle_pre t htT, Real.exp_pos ((gam - 1) * t / η)]
      have hproj := ex1Proj_z_ge (ρ := ρ) (x := sol t) hge_branch
      have hflow0 : (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t)) 0 =
          (x₀ 0 * (gam - 1) / η) * Real.exp ((gam - 1) * t / η) := by
        rw [(ex1_flow_coords (sol t)).1, hproj, hs0_eq]
        change η⁻¹ * (gam * _ - _) = _; ring
      have hflow1 : (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t)) 1 =
          (x₀ 1 * (bet - 1) / η) * Real.exp ((bet - 1) * t / η) := by
        rw [(ex1_flow_coords (sol t)).2, hproj, hs1_eq]
        change η⁻¹ * (bet * _ - _) = _; ring
      have hgoal : iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t) =
          WithLp.toLp 2 ![if t ≤ T then (x₀ 0 * (gam - 1) / η) * Real.exp ((gam - 1) * t / η)
            else -(bet * c2 / 2 / η) * Real.exp (-(t - T) / η),
            if t ≤ T then (x₀ 1 * (bet - 1) / η) * Real.exp ((bet - 1) * t / η)
            else -(-(sgn * (gam * c2 / 2)) / η) * Real.exp (-(t - T) / η)] := by
        ext i; fin_cases i <;> [simp [htT, hflow0]; simp [htT, hflow1]]
      rw [hgoal]; exact hasDerivWithinAt_fin2 hsol0 hsol1 (hd0 t ht) (hd1 t ht)
    · set θ : ℝ := Real.exp (-(t - T) / η)
      have hθ_lt1 : θ < 1 := Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr (lt_of_not_ge htT))) hη)
      have hs0_eq : (sol t) 0 = c1 + (bet * c2 / 2) * θ := by
        rw [hsol0, ite_eq_right_iff.mpr fun hle ↦ (htT hle).elim]
      have hs1_eq : (sol t) 1 = sgn * (c1 - (gam * c2 / 2) * θ) := by
        rw [hsol1, ite_eq_right_iff.mpr fun hle ↦ (htT hle).elim]; ring
      have hsgn_s1 : sgn * (sol t) 1 = c1 - (gam * c2 / 2) * θ := by
        rw [hs1_eq, ← mul_assoc, hsgn_sq, one_mul]
      have hgap_pos : bet * (sgn * (sol t) 1) - gam * (sol t) 0 > 0 := by
        rw [hs0_eq, hsgn_s1]
        have heq : bet * (c1 - gam * c2 / 2 * θ) - gam * (c1 + bet * c2 / 2 * θ) =
            (bet - gam) * c1 * (1 - θ) := by
          linear_combination -θ * hbg_c2
        rw [heq]
        exact mul_pos (mul_pos hsub_bg hc1_pos) (sub_pos.mpr hθ_lt1)
      have hsum_pos : gam * (sol t) 0 + bet * (sgn * (sol t) 1) = 2 * c1 := by
        rw [hs0_eq, hsgn_s1]; linear_combination c1 * hsum_bg
      have hproj : iqpProj ex1A ex1b ex1Feasible_nonempty
          ((sol t) - ρ⁻¹ • (ex1Q.toEuclideanLin (sol t) + ex1q)) =
          WithLp.toLp 2 ![c1, sgn * c1] := by
        rcases hsgn with rfl | rfl
        · rw [one_mul] at hgap_pos hsum_pos ⊢
          have hp := ex1Proj_z_mid_pos (x := sol t) (abs_lt.mpr ⟨by linarith, by linarith⟩)
          rw [hp]; ext i; fin_cases i <;> dsimp [gam, bet] at hsum_pos ⊢ <;> linarith
        · rw [neg_one_mul] at hgap_pos hsum_pos ⊢
          have hp := ex1Proj_z_mid_neg (x := sol t) (abs_lt.mpr ⟨by linarith, by linarith⟩)
          rw [hp]; ext i; fin_cases i <;> dsimp [gam, bet] at hsum_pos ⊢ <;> linarith
      have hflow0 : (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t)) 0 =
          -(bet * c2 / 2 / η) * θ := by
        rw [(ex1_flow_coords (sol t)).1, hproj, hs0_eq]
        change η⁻¹ * (c1 - (c1 + bet * c2 / 2 * θ)) = _; ring
      have hflow1 : (iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t)) 1 =
          -(-(sgn * (gam * c2 / 2)) / η) * θ := by
        rw [(ex1_flow_coords (sol t)).2, hproj, hs1_eq]
        change η⁻¹ * (sgn * c1 - sgn * (c1 - gam * c2 / 2 * θ)) = _; ring
      have hgoal : iqpFlowField ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ (sol t) =
          WithLp.toLp 2 ![if t ≤ T then (x₀ 0 * (gam - 1) / η) * Real.exp ((gam - 1) * t / η)
            else -(bet * c2 / 2 / η) * Real.exp (-(t - T) / η),
            if t ≤ T then (x₀ 1 * (bet - 1) / η) * Real.exp ((bet - 1) * t / η)
            else -(-(sgn * (gam * c2 / 2)) / η) * Real.exp (-(t - T) / η)] := by
        ext i; fin_cases i <;> [simp [htT, hflow0, θ]; simp [htT, hflow1, θ]]
      rw [hgoal]; exact hasDerivWithinAt_fin2 hsol0 hsol1 (hd0 t ht) (hd1 t ht)
  have heq := eq_iqpTrajectory_of_hasDerivWithinAt_Ici ex1Q ex1q ex1A ex1b ex1Feasible_nonempty
    η ρ x₀ hcont h0 hderiv
  refine ⟨hT_nn, hc1_pos, fun t ht ↦ (heq t ht).symm, ?_⟩
  have hlim0 : Tendsto (fun t : ℝ ↦ (sol t) 0) atTop (𝓝 c1) :=
    (tendsto_c_add_exp_neg hη c1 (bet * c2 / 2) T).congr'
      (by filter_upwards [eventually_gt_atTop T] with t ht
          rw [hsol0, ite_eq_right_iff.mpr fun hle ↦ (hle.not_gt ht).elim])
  have hlim1 : Tendsto (fun t : ℝ ↦ (sol t) 1) atTop (𝓝 (sgn * c1)) :=
    (tendsto_c_add_exp_neg hη (sgn * c1) (-(sgn * (gam * c2 / 2))) T).congr'
      (by filter_upwards [eventually_gt_atTop T] with t ht
          rw [hsol1, ite_eq_right_iff.mpr fun hle ↦ (hle.not_gt ht).elim])
  exact (tendsto_fin2_of_coords hlim0 hlim1).congr' (eventually_atTop.mpr ⟨0, heq⟩)

/-- **Example 1, Case 3 ($0 < \sigma_0 \le \gamma/\beta$)** (`\eqref{eq:ex_sol2}`): when
$x_1^0 > 0$, $\rho > 2$, and $0 < x_2^0/x_1^0 \le \gamma/\beta$, the trajectory switches at
$T_1 = \frac{\eta}{\beta - \gamma}\ln\frac{\gamma}{\sigma_0 \beta} \ge 0$ and converges to
$(c_1, c_1) \in E_+ \subseteq C_*$. -/
theorem ex1Trajectory_case3_pos {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx0_0 : 0 < x₀ 0) (hx0_1 : 0 < x₀ 1)
    (hcase : (1 + 2 / ρ) * x₀ 1 ≤ (1 - 2 / ρ) * x₀ 0) :
    let gam : ℝ := 1 - 2 / ρ
    let bet : ℝ := 1 + 2 / ρ
    let sig0 : ℝ := x₀ 1 / x₀ 0
    let T1 : ℝ := (η / (bet - gam)) * Real.log (gam / (sig0 * bet))
    let c1 : ℝ := gam * x₀ 0 * Real.exp ((gam - 1) * T1 / η)
    let c2 : ℝ := x₀ 0 * Real.exp ((gam - 1) * T1 / η) - x₀ 1 * Real.exp ((bet - 1) * T1 / η)
    let sol : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t ≤ T1 then
        WithLp.toLp 2 ![x₀ 0 * Real.exp ((gam - 1) * t / η),
          x₀ 1 * Real.exp ((bet - 1) * t / η)]
      else
        WithLp.toLp 2 ![c1 + (bet * c2 / 2) * Real.exp (-(t - T1) / η),
          c1 - (gam * c2 / 2) * Real.exp (-(t - T1) / η)]
    0 ≤ T1 ∧ 0 < c1 ∧
    (∀ t ≥ (0 : ℝ),
      iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀ t = sol t) ∧
    WithLp.toLp 2 ![c1, c1] ∈ ex1EPlus ∧
    WithLp.toLp 2 ![c1, c1] ∈ iqpKKTSet ex1Q ex1q ex1A ex1b ∧
    Tendsto (iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀) atTop
      (𝓝 (WithLp.toLp 2 ![c1, c1])) := by
  dsimp only
  have hbet_pos : 0 < (1 + 2 / ρ : ℝ) := by positivity
  have hT_eq : (η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
      Real.log ((1 - 2 / ρ) * x₀ 0 / ((1 + 2 / ρ) * (1 * x₀ 1))) =
      (η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
        Real.log ((1 - 2 / ρ) / (x₀ 1 / x₀ 0 * (1 + 2 / ρ))) := by
    congr 2; field_simp [hx0_0.ne', hx0_1.ne', hbet_pos.ne']
  obtain ⟨hT, hc1, hsol, hlim⟩ := ex1_case3_switching (sgn := 1) hη hρ (Or.inl rfl)
    hx0_0 (by simpa using hx0_1) (by simpa using hcase)
  rw [hT_eq] at hT hc1 hsol hlim
  simp only [one_mul] at hc1 hsol hlim
  have hmem : WithLp.toLp 2 ![(1 - 2 / ρ) * x₀ 0 * Real.exp (((1 - 2 / ρ) - 1) *
      ((η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
        Real.log ((1 - 2 / ρ) / (x₀ 1 / x₀ 0 * (1 + 2 / ρ)))) / η),
      (1 - 2 / ρ) * x₀ 0 * Real.exp (((1 - 2 / ρ) - 1) *
        ((η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
          Real.log ((1 - 2 / ρ) / (x₀ 1 / x₀ 0 * (1 + 2 / ρ)))) / η)] ∈ ex1EPlus :=
    ⟨hc1.le, rfl⟩
  exact ⟨hT, hc1, hsol, hmem, (by rw [ex1KKTSet_eq]; exact Or.inl hmem), hlim⟩

/-- **Example 1, Case 3 ($-\gamma/\beta \le \sigma_0 < 0$)** (`\ref{ex:1}`): when
$x_1^0 > 0$, $\rho > 2$, and $-\gamma/\beta \le x_2^0/x_1^0 < 0$, the trajectory switches at
$T_2 = \frac{\eta}{\beta - \gamma}\ln\frac{\gamma}{-\sigma_0 \beta} \ge 0$ and converges to
$(c_1, -c_1) \in E_- \subseteq C_*$. -/
theorem ex1Trajectory_case3_neg {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx0_0 : 0 < x₀ 0) (hx0_1 : x₀ 1 < 0)
    (hcase : (1 + 2 / ρ) * (-x₀ 1) ≤ (1 - 2 / ρ) * x₀ 0) :
    let gam : ℝ := 1 - 2 / ρ
    let bet : ℝ := 1 + 2 / ρ
    let sig0 : ℝ := x₀ 1 / x₀ 0
    let T2 : ℝ := (η / (bet - gam)) * Real.log (gam / (-sig0 * bet))
    let c1 : ℝ := gam * x₀ 0 * Real.exp ((gam - 1) * T2 / η)
    let c2 : ℝ := x₀ 0 * Real.exp ((gam - 1) * T2 / η) + x₀ 1 * Real.exp ((bet - 1) * T2 / η)
    let sol : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t ≤ T2 then
        WithLp.toLp 2 ![x₀ 0 * Real.exp ((gam - 1) * t / η),
          x₀ 1 * Real.exp ((bet - 1) * t / η)]
      else
        WithLp.toLp 2 ![c1 + (bet * c2 / 2) * Real.exp (-(t - T2) / η),
          -c1 + (gam * c2 / 2) * Real.exp (-(t - T2) / η)]
    0 ≤ T2 ∧ 0 < c1 ∧
    (∀ t ≥ (0 : ℝ),
      iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀ t = sol t) ∧
    WithLp.toLp 2 ![c1, -c1] ∈ ex1EMinus ∧
    WithLp.toLp 2 ![c1, -c1] ∈ iqpKKTSet ex1Q ex1q ex1A ex1b ∧
    Tendsto (iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀) atTop
      (𝓝 (WithLp.toLp 2 ![c1, -c1])) := by
  dsimp only
  have hbet_pos : 0 < (1 + 2 / ρ : ℝ) := by positivity
  have hT_eq : (η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
      Real.log ((1 - 2 / ρ) * x₀ 0 / ((1 + 2 / ρ) * (-1 * x₀ 1))) =
      (η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
        Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ))) := by
    congr 2; field_simp [hx0_0.ne', hx0_1.ne', hbet_pos.ne']
  obtain ⟨hT, hc1, hsol, hlim⟩ := ex1_case3_switching (sgn := -1) hη hρ (Or.inr rfl)
    hx0_0 (by simpa using neg_pos.mpr hx0_1) (by simpa using hcase)
  rw [hT_eq] at hT hc1 hsol hlim
  have hsol' : ∀ t ≥ (0 : ℝ),
      iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀ t =
        if t ≤ (η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
            Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ))) then
          WithLp.toLp 2 ![x₀ 0 * Real.exp (((1 - 2 / ρ) - 1) * t / η),
            x₀ 1 * Real.exp (((1 + 2 / ρ) - 1) * t / η)]
        else
          WithLp.toLp 2 ![(1 - 2 / ρ) * x₀ 0 * Real.exp (((1 - 2 / ρ) - 1) *
              ((η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
                Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ)))) / η) +
              (1 + 2 / ρ) * (x₀ 0 * Real.exp (((1 - 2 / ρ) - 1) *
                ((η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
                  Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ)))) / η) +
                x₀ 1 * Real.exp (((1 + 2 / ρ) - 1) *
                  ((η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
                    Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ)))) / η)) / 2 *
                Real.exp (-(t - (η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
                  Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ)))) / η),
            -((1 - 2 / ρ) * x₀ 0 * Real.exp (((1 - 2 / ρ) - 1) *
              ((η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
                Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ)))) / η)) +
              (1 - 2 / ρ) * (x₀ 0 * Real.exp (((1 - 2 / ρ) - 1) *
                ((η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
                  Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ)))) / η) +
                x₀ 1 * Real.exp (((1 + 2 / ρ) - 1) *
                  ((η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
                    Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ)))) / η)) / 2 *
                Real.exp (-(t - (η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
                  Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ)))) / η)] := by
    intro t ht
    refine (hsol t ht).trans ?_
    dsimp only
    split_ifs with htT
    · rfl
    · ext i; fin_cases i
      · change _ + _ = _ + _; ring
      · change -1 * (_ - _) = -_ + _; ring
  have hmem : WithLp.toLp 2 ![(1 - 2 / ρ) * x₀ 0 * Real.exp (((1 - 2 / ρ) - 1) *
      ((η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
        Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ)))) / η),
      -((1 - 2 / ρ) * x₀ 0 * Real.exp (((1 - 2 / ρ) - 1) *
        ((η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
          Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ)))) / η))] ∈ ex1EMinus :=
    ⟨hc1.le, by simp⟩
  have hlim' : Tendsto (iqpTrajectory ex1Q ex1q ex1A ex1b ex1Feasible_nonempty η ρ x₀) atTop
      (𝓝 (WithLp.toLp 2 ![(1 - 2 / ρ) * x₀ 0 * Real.exp (((1 - 2 / ρ) - 1) *
        ((η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
          Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ)))) / η),
        -((1 - 2 / ρ) * x₀ 0 * Real.exp (((1 - 2 / ρ) - 1) *
          ((η / ((1 + 2 / ρ) - (1 - 2 / ρ))) *
            Real.log ((1 - 2 / ρ) / (-(x₀ 1 / x₀ 0) * (1 + 2 / ρ)))) / η))])) := by
    simpa [neg_one_mul] using hlim
  exact ⟨hT, hc1, hsol', hmem, (by rw [ex1KKTSet_eq]; exact Or.inr hmem), hlim'⟩

end ExampleOneTrajectories

end Papers.arxiv_2609_06088
