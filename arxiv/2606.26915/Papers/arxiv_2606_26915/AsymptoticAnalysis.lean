module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Kun Xu, "Wave-Particle
   Decomposition for Kinetic Equations I: Theory and Numerics", arXiv:2606.26915 (v1),
   https://arxiv.org/abs/2606.26915v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2606_26915.MacroMicroScheme
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiscale Asymptotic Analysis and Regime-Adaptive Scaling

This module formalizes Section 4 of Liu and Xu (`arXiv:2606.26915v1`, `wpd.tex`), proving:
- **Theorem 1** (`thm:ap`, Eq. `(eq:ap_limit_update)`): Asymptotic-preserving continuum limit as
  $\chi_i^\ast = \min(\chi_i, \min_{j \in N(i)} \eta_{ij}) \to \infty$, showing that the WPD
  finite-volume update recovers the Navier–Stokes GKS discretization up to an exponentially
  small correction $\mathcal{O}\bigl((1 + \chi_i^\ast)e^{-\chi_i^\ast}\bigr)$ and converges to
  it as $\chi_i^\ast \to \infty$.
- **Proposition 2** (`prop:rarefied_consistency`, Eq. `(eq:rarefied_limit_flux)`): Rarefied-limit
  consistency as $\eta_{ij} \to 0$ and $\chi_i \to 0$, showing $\mathcal{A}_{0,ij} = \eta_{ij} +
  \mathcal{O}(\eta_{ij}^2)$, $\mathcal{A}_{1,ij} = \frac{1}{2}\eta_{ij}^2 +
  \mathcal{O}(\eta_{ij}^3)$, $\beta_i = e^{-\chi_i} = 1 + \mathcal{O}(\chi_i) \to 1$, and
  $\mathbf{F}_{ij} = \mathbf{F}_{\mathcal{P},ij} + \mathcal{O}(\eta_{ij})$ for bounded variable
  GKS fluxes.
- **Theorem 2** (`thm:ra`, Eqs. `(eq:beta_monotonicity)` and `(eq:expected_particle_number)`):
  Strict anti-monotonicity $\partial \beta_i / \partial \chi_i = -e^{-\chi_i} < 0$ of the
  particle collisionless factor, exact derivation of $\mathbb{E}[N_i] = (\rho_i |\Omega_i| / m_p)
  e^{-\mathcal{T}_i / \tau_i}$ from the velocity-space mass moment of `particleOperator` on
  `globalMaxwellian`, strict decrease in $\chi_i$, and exponential decay to $0$ as
  $\mathcal{T}_i \to \infty$.
- **Proposition 3** (`prop:local_horizon_reduction`, Eq. `(eq:local_vs_global_beta)`): Local-horizon
  reduction on nonuniform meshes ($\Delta t_{\min} = \min_i \Delta t_{i,\mathrm{loc}}$), proving
  $\beta_i^l \le \beta_i^g$ and $\beta_i^l / \beta_i^g =
  \exp\bigl(-\mathrm{CFL}_l (\Delta t_{i,\mathrm{loc}} - \Delta t_{\min}) / \tau_i\bigr) \le 1$,
  instantiated on a non-degenerate two-cell nonuniform mesh.
-/

public section

namespace Papers.arxiv_2606_26915

open Filter Topology Asymptotics intervalIntegral MeasureTheory NumericalAnalysis.FiniteVolume

section ContinuumLimit

/-- Cellwise local horizon-to-relaxation ratio $\chi_i = \mathcal{T}_i / \tau_i$
(`wpd.tex`, Eq. `(eq:chi_def)`). -/
noncomputable def cellHorizonRatio (T τ : ℝ) : ℝ :=
  T / τ

/-- Particle collisionless factor $\beta_i = e^{-\chi_i}$
(`wpd.tex`, Eqs. `(eq:chi_def)` and `(eq:beta_particle_fraction)`). -/
noncomputable def particleCollisionlessFactor (χ : ℝ) : ℝ :=
  Real.exp (-χ)

theorem particleCollisionlessFactor_def (χ : ℝ) :
    particleCollisionlessFactor χ = Real.exp (-χ) := by
  unfold particleCollisionlessFactor; rfl

/-- Wave fraction $\beta_W = 1 - \beta_P$ (`wpd.tex`, Section 5.2). -/
noncomputable def waveFraction (χ : ℝ) : ℝ :=
  1 - particleCollisionlessFactor χ

theorem waveFraction_add_particleCollisionlessFactor (χ : ℝ) :
    waveFraction χ + particleCollisionlessFactor χ = 1 := by
  unfold waveFraction
  ring

/-- Minimum horizon-to-relaxation ratio $\chi_i^\ast = \min(\chi_i, \min_{j \in N(i)} \eta_{ij})$
(`wpd.tex`, Theorem 1). -/
noncomputable def minHorizonRatio {ι : Type*} (neighbors : Finset ι) (hne : neighbors.Nonempty)
    (χi : ℝ) (η : ι → ℝ) : ℝ :=
  min χi (neighbors.inf' hne η)

theorem minHorizonRatio_le_cell {ι : Type*} {neighbors : Finset ι} (hne : neighbors.Nonempty)
    (χi : ℝ) (η : ι → ℝ) :
    minHorizonRatio neighbors hne χi η ≤ χi := by
  unfold minHorizonRatio
  exact min_le_left _ _

theorem minHorizonRatio_le_face {ι : Type*} {neighbors : Finset ι} (hne : neighbors.Nonempty)
    (χi : ℝ) (η : ι → ℝ) {j : ι} (hj : j ∈ neighbors) :
    minHorizonRatio neighbors hne χi η ≤ η j := by
  unfold minHorizonRatio
  exact (min_le_right _ _).trans (Finset.inf'_le η hj)

/-- Exact residual $1 - \mathcal{A}_{0,ij} = e^{-\eta_{ij}}$ (`wpd.tex`, Proof of Theorem 1). -/
theorem one_sub_horizonWeightA0 (η : ℝ) :
    1 - horizonWeightA0 η = Real.exp (-η) := by
  rw [horizonWeightA0_def]
  ring

/-- Exact residual $1 - \mathcal{A}_{1,ij} = (1 + \eta_{ij})e^{-\eta_{ij}}$
(`wpd.tex`, Proof of Theorem 1). -/
theorem one_sub_horizonWeightA1 (η : ℝ) :
    1 - horizonWeightA1 η = (1 + η) * Real.exp (-η) := by
  rw [horizonWeightA1_def]
  ring

/-- Monotone decay of the continuum-limit envelope $g(\eta) = (1 + \eta)e^{-\eta}$ for
$0 \le \eta_1 \le \eta_2$. -/
theorem one_add_mul_exp_neg_anti {η1 η2 : ℝ} (h1 : 0 ≤ η1) (hle : η1 ≤ η2) :
    (1 + η2) * Real.exp (-η2) ≤ (1 + η1) * Real.exp (-η1) := by
  have hanti : AntitoneOn (fun x : ℝ ↦ (1 + x) * Real.exp (-x)) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx0 : 0 ≤ x := le_of_lt hx
    have hd : HasDerivAt (fun u : ℝ ↦ (1 + u) * Real.exp (-u)) (-x * Real.exp (-x)) x := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      convert hlin.mul hexp using 1
      ring
    rw [hd.deriv]
    have hexp_pos : 0 ≤ Real.exp (-x) := Real.exp_nonneg _
    nlinarith
  exact hanti h1 (h1.trans hle) hle

/-- Exponential bound $0 \le 1 - \mathcal{A}_{0}(\eta) \le (1 + \chi^\ast)e^{-\chi^\ast}$
for $0 \le \chi^\ast \le \eta$. -/
theorem one_sub_horizonWeightA0_le_envelope {χStar η : ℝ} (hχ : 0 ≤ χStar) (hle : χStar ≤ η) :
    0 ≤ 1 - horizonWeightA0 η ∧
      1 - horizonWeightA0 η ≤ (1 + χStar) * Real.exp (-χStar) := by
  rw [one_sub_horizonWeightA0]
  have hη : 0 ≤ η := hχ.trans hle
  have hexp_nonneg : 0 ≤ Real.exp (-η) := Real.exp_nonneg _
  refine ⟨hexp_nonneg, ?_⟩
  calc
    Real.exp (-η) ≤ (1 + η) * Real.exp (-η) := by nlinarith
    _ ≤ (1 + χStar) * Real.exp (-χStar) := one_add_mul_exp_neg_anti hχ hle

/-- Exponential bound $0 \le 1 - \mathcal{A}_{1}(\eta) \le (1 + \chi^\ast)e^{-\chi^\ast}$
for $0 \le \chi^\ast \le \eta$. -/
theorem one_sub_horizonWeightA1_le_envelope {χStar η : ℝ} (hχ : 0 ≤ χStar) (hle : χStar ≤ η) :
    0 ≤ 1 - horizonWeightA1 η ∧
      1 - horizonWeightA1 η ≤ (1 + χStar) * Real.exp (-χStar) := by
  rw [one_sub_horizonWeightA1]
  have hη : 0 ≤ η := hχ.trans hle
  have hexp_nonneg : 0 ≤ Real.exp (-η) := Real.exp_nonneg _
  exact ⟨by positivity, one_add_mul_exp_neg_anti hχ hle⟩

/-- Bound on `particleCollisionlessFactor` by the continuum-limit envelope
$(1 + \chi^\ast)e^{-\chi^\ast}$ when $0 \le \chi^\ast \le \chi$. -/
theorem particleCollisionlessFactor_le_envelope {χStar χ : ℝ} (hχ : 0 ≤ χStar) (hle : χStar ≤ χ) :
    0 ≤ particleCollisionlessFactor χ ∧
      particleCollisionlessFactor χ ≤ (1 + χStar) * Real.exp (-χStar) := by
  rw [particleCollisionlessFactor_def, ← one_sub_horizonWeightA0]
  exact one_sub_horizonWeightA0_le_envelope hχ hle

/-- Convergence $(1 + \eta)e^{-\eta} \to 0$ as $\eta \to \infty$. -/
theorem tendsto_one_add_mul_exp_neg_atTop :
    Tendsto (fun η : ℝ ↦ (1 + η) * Real.exp (-η)) atTop (nhds 0) := by
  have h0 : Tendsto (fun η : ℝ ↦ η ^ 0 * Real.exp (-η)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 : Tendsto (fun η : ℝ ↦ η ^ 1 * Real.exp (-η)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hsum : Tendsto (fun η : ℝ ↦ (η ^ 0 * Real.exp (-η)) + (η ^ 1 * Real.exp (-η)))
      atTop (nhds (0 + 0)) := h0.add h1
  rw [add_zero] at hsum
  refine hsum.congr fun η ↦ ?_
  simp only [pow_zero, pow_one]
  ring

/-- Continuum-limit convergence $\mathcal{A}_0(\eta) \to 1$ as $\eta \to \infty$
(`wpd.tex`, Proof of Theorem 1). -/
theorem tendsto_horizonWeightA0_atTop :
    Tendsto horizonWeightA0 atTop (nhds 1) := by
  have h0 : Tendsto (fun η : ℝ ↦ Real.exp (-η)) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h0
  rw [sub_zero] at hsub
  exact hsub.congr fun η ↦ (horizonWeightA0_def η).symm

/-- Continuum-limit convergence $\mathcal{A}_1(\eta) \to 1$ as $\eta \to \infty$
(`wpd.tex`, Proof of Theorem 1). -/
theorem tendsto_horizonWeightA1_atTop :
    Tendsto horizonWeightA1 atTop (nhds 1) := by
  have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_one_add_mul_exp_neg_atTop
  rw [sub_zero] at hsub
  exact hsub.congr fun η ↦ (horizonWeightA1_def η).symm

/-- **Theorem 1** (`thm:ap`, `wpd.tex` Eq. `(eq:ap_limit_update)` — Quantitative estimate):
when the wave flux at each interface $j \in N(i)$ is given by
$\mathbf{F}_{\mathcal{W},ij} = \mathcal{A}_{0,ij}\mathbf{F}_{\mathrm{E},ij}^{\mathrm{GKS}}
+ \mathcal{A}_{1,ij}\mathbf{F}_{\mathrm{vis},ij}^{\mathrm{GKS}}$ with bounded GKS fluxes
$|\mathbf{F}_{\mathrm{E},ij}^{\mathrm{GKS}}|, |\mathbf{F}_{\mathrm{vis},ij}^{\mathrm{GKS}}|
\le M_F$ and exponentially small surviving particle flux
$|\mathbf{F}_{\mathcal{P},ij}| \le M_P (1 + \chi_i^\ast)e^{-\chi_i^\ast}$, the difference
between the WPD conservative update and the Navier–Stokes GKS update satisfies
$$\left|\mathbf{U}_i^{n+1,\mathrm{WPD}} - \mathbf{U}_i^{n+1,\mathrm{NS-GKS}}\right|
\le \left(\frac{|\Delta t|}{|\Omega_i|} \sum_{j \in N(i)} |\Gamma_{ij}| (2 M_F + M_P)\right)
  (1 + \chi_i^\ast) e^{-\chi_i^\ast}.$$ -/
theorem asymptotic_preserving_continuum_bound {ι : Type*} (neighbors : Finset ι)
    (U dt vol : ℝ) (FE Fvis FP area η : ι → ℝ) {χStar MF MP : ℝ}
    (hχ : 0 ≤ χStar)
    (hη_ge : ∀ j ∈ neighbors, χStar ≤ η j)
    (hFE : ∀ j ∈ neighbors, |FE j| ≤ MF)
    (hFvis : ∀ j ∈ neighbors, |Fvis j| ≤ MF)
    (hFP : ∀ j ∈ neighbors, |FP j| ≤ MP * ((1 + χStar) * Real.exp (-χStar))) :
    |fvConservativeUpdate neighbors U dt vol
        (fun j ↦ horizonWeightA0 (η j) * FE j + horizonWeightA1 (η j) * Fvis j) FP area -
      fvConservativeUpdate neighbors U dt vol FE Fvis area| ≤
      (|dt| / |vol| * (∑ j ∈ neighbors, |area j|) * (2 * MF + MP)) *
        ((1 + χStar) * Real.exp (-χStar)) := by
  let env : ℝ := (1 + χStar) * Real.exp (-χStar)
  have henv : 0 ≤ env := by dsimp only [env]; positivity
  have hdiff_eq :
      fvConservativeUpdate neighbors U dt vol
          (fun j ↦ horizonWeightA0 (η j) * FE j + horizonWeightA1 (η j) * Fvis j) FP area -
        fvConservativeUpdate neighbors U dt vol FE Fvis area =
      (dt / vol) * ∑ j ∈ neighbors,
        ((1 - horizonWeightA0 (η j)) * FE j +
          (1 - horizonWeightA1 (η j)) * Fvis j - FP j) * area j := by
    rw [fvConservativeUpdate_def, fvConservativeUpdate_def]
    have hsum :
        (∑ j ∈ neighbors, (FE j + Fvis j) * area j) -
        (∑ j ∈ neighbors,
          ((horizonWeightA0 (η j) * FE j + horizonWeightA1 (η j) * Fvis j) + FP j) * area j) =
        ∑ j ∈ neighbors,
          ((1 - horizonWeightA0 (η j)) * FE j +
            (1 - horizonWeightA1 (η j)) * Fvis j - FP j) * area j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    calc
      (U - (dt / vol) * ∑ j ∈ neighbors,
          ((horizonWeightA0 (η j) * FE j + horizonWeightA1 (η j) * Fvis j) + FP j) * area j) -
        (U - (dt / vol) * ∑ j ∈ neighbors, (FE j + Fvis j) * area j) =
          (dt / vol) * ((∑ j ∈ neighbors, (FE j + Fvis j) * area j) -
            (∑ j ∈ neighbors,
              ((horizonWeightA0 (η j) * FE j + horizonWeightA1 (η j) * Fvis j) + FP j) *
                area j)) := by ring
      _ = _ := by rw [hsum]
  rw [hdiff_eq, abs_mul, abs_div]
  have hterm : ∀ j ∈ neighbors,
      |((1 - horizonWeightA0 (η j)) * FE j +
        (1 - horizonWeightA1 (η j)) * Fvis j - FP j) * area j| ≤
      ((2 * MF + MP) * env) * |area j| := by
    intro j hj
    obtain ⟨hA0_nn, hA0_le⟩ := one_sub_horizonWeightA0_le_envelope hχ (hη_ge j hj)
    obtain ⟨hA1_nn, hA1_le⟩ := one_sub_horizonWeightA1_le_envelope hχ (hη_ge j hj)
    have h1 : |(1 - horizonWeightA0 (η j)) * FE j| ≤ env * MF := by
      rw [abs_mul, abs_of_nonneg hA0_nn]
      exact mul_le_mul hA0_le (hFE j hj) (abs_nonneg _) henv
    have h2 : |(1 - horizonWeightA1 (η j)) * Fvis j| ≤ env * MF := by
      rw [abs_mul, abs_of_nonneg hA1_nn]
      exact mul_le_mul hA1_le (hFvis j hj) (abs_nonneg _) henv
    have h3 : |FP j| ≤ MP * env := hFP j hj
    have htri :
        |(1 - horizonWeightA0 (η j)) * FE j +
          (1 - horizonWeightA1 (η j)) * Fvis j - FP j| ≤
        (2 * MF + MP) * env := by
      have htri1 := abs_sub
        ((1 - horizonWeightA0 (η j)) * FE j + (1 - horizonWeightA1 (η j)) * Fvis j) (FP j)
      have htri2 := abs_add_le
        ((1 - horizonWeightA0 (η j)) * FE j) ((1 - horizonWeightA1 (η j)) * Fvis j)
      linarith
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right htri (abs_nonneg _)
  have hsum_le :
      |∑ j ∈ neighbors,
        ((1 - horizonWeightA0 (η j)) * FE j +
          (1 - horizonWeightA1 (η j)) * Fvis j - FP j) * area j| ≤
      ((2 * MF + MP) * env) * ∑ j ∈ neighbors, |area j| := by
    calc
      |∑ j ∈ neighbors,
          ((1 - horizonWeightA0 (η j)) * FE j +
             (1 - horizonWeightA1 (η j)) * Fvis j - FP j) * area j| ≤
        ∑ j ∈ neighbors,
          |((1 - horizonWeightA0 (η j)) * FE j +
            (1 - horizonWeightA1 (η j)) * Fvis j - FP j) * area j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ neighbors, ((2 * MF + MP) * env) * |area j| :=
          Finset.sum_le_sum hterm
      _ = ((2 * MF + MP) * env) * ∑ j ∈ neighbors, |area j| :=
          (Finset.mul_sum _ _ _).symm
  have hcoeff_nn : 0 ≤ |dt| / |vol| := by positivity
  calc
    |dt| / |vol| * |∑ j ∈ neighbors,
        ((1 - horizonWeightA0 (η j)) * FE j +
          (1 - horizonWeightA1 (η j)) * Fvis j - FP j) * area j| ≤
      |dt| / |vol| * (((2 * MF + MP) * env) * ∑ j ∈ neighbors, |area j|) :=
        mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
    _ = (|dt| / |vol| * (∑ j ∈ neighbors, |area j|) * (2 * MF + MP)) * env := by ring

/-- **Theorem 1** (`thm:ap`, `wpd.tex` Eq. `(eq:ap_limit_update)` — Cellwise `minHorizonRatio`
form): with $\chi_i^\ast = \min(\chi_i, \min_{j \in N(i)} \eta_{ij}) \ge 0$, bounded GKS fluxes
$|\mathbf{F}_{\mathrm{E},ij}^{\mathrm{GKS}}| \le M_F$ and
$|\mathbf{F}_{\mathrm{vis},ij}^{\mathrm{GKS}}| \le M_F$, and particle flux controlled by the
surviving collisionless factor $|\mathbf{F}_{\mathcal{P},ij}| \le M_P \beta_i = M_P e^{-\chi_i}$
(`wpd.tex`, line 965), the WPD update satisfies Eq. `(eq:ap_limit_update)` in terms of
`minHorizonRatio`. -/
theorem asymptotic_preserving_continuum_update {ι : Type*} {neighbors : Finset ι}
    (hne : neighbors.Nonempty) (U dt vol : ℝ) (FE Fvis FP area η : ι → ℝ)
    {χi MF MP : ℝ}
    (hχStar : 0 ≤ minHorizonRatio neighbors hne χi η)
    (hMP : 0 ≤ MP)
    (hFE : ∀ j ∈ neighbors, |FE j| ≤ MF)
    (hFvis : ∀ j ∈ neighbors, |Fvis j| ≤ MF)
    (hFP : ∀ j ∈ neighbors, |FP j| ≤ MP * particleCollisionlessFactor χi) :
    let χStar := minHorizonRatio neighbors hne χi η
    |fvConservativeUpdate neighbors U dt vol
        (fun j ↦ horizonWeightA0 (η j) * FE j + horizonWeightA1 (η j) * Fvis j) FP area -
      fvConservativeUpdate neighbors U dt vol FE Fvis area| ≤
      (|dt| / |vol| * (∑ j ∈ neighbors, |area j|) * (2 * MF + MP)) *
        ((1 + χStar) * Real.exp (-χStar)) := by
  intro χStar
  refine asymptotic_preserving_continuum_bound neighbors U dt vol FE Fvis FP area η
    hχStar (fun j hj ↦ minHorizonRatio_le_face hne χi η hj) hFE hFvis fun j hj ↦ ?_
  obtain ⟨_, hβ_le⟩ :=
    particleCollisionlessFactor_le_envelope hχStar (minHorizonRatio_le_cell hne χi η)
  exact (hFP j hj).trans (mul_le_mul_of_nonneg_left hβ_le hMP)

/-- **Theorem 1** (`thm:ap`, `wpd.tex` Eq. `(eq:ap_limit_update)` — Asymptotic convergence):
as $\chi^\ast \to \infty$, the $\mathcal{O}\bigl((1 + \chi^\ast)e^{-\chi^\ast}\bigr) =
\mathcal{O}(1 - \mathcal{A}_1(\chi^\ast))$ error envelope vanishes, so any WPD finite-volume
update family satisfying the Theorem 1 hypotheses converges to the Navier–Stokes GKS update as
`minHorizonRatio` tends to `atTop`. -/
theorem asymptotic_preserving_continuum_tendsto (C : ℝ) :
    Tendsto (fun χStar : ℝ ↦ C * (1 - horizonWeightA1 χStar)) atTop (nhds 0) := by
  have h0 : Tendsto (fun χStar : ℝ ↦ C * ((1 + χStar) * Real.exp (-χStar))) atTop (nhds 0) := by
    simpa using tendsto_one_add_mul_exp_neg_atTop.const_mul C
  exact h0.congr fun χStar ↦ by rw [one_sub_horizonWeightA1]

theorem asymptotic_preserving_continuum_update_tendsto {α ι : Type*} {l : Filter α}
    {neighbors : Finset ι} (hne : neighbors.Nonempty)
    (U dt vol : ℝ) (area : ι → ℝ) (FE Fvis FP η : α → ι → ℝ) (χi : α → ℝ)
    {MF MP : ℝ} (hMP : 0 ≤ MP)
    (hχ_top : Tendsto (fun s ↦ minHorizonRatio neighbors hne (χi s) (η s)) l atTop)
    (hFE : ∀ᶠ s in l, ∀ j ∈ neighbors, |FE s j| ≤ MF)
    (hFvis : ∀ᶠ s in l, ∀ j ∈ neighbors, |Fvis s j| ≤ MF)
    (hFP : ∀ᶠ s in l, ∀ j ∈ neighbors, |FP s j| ≤ MP * particleCollisionlessFactor (χi s)) :
    Tendsto (fun s ↦
      fvConservativeUpdate neighbors U dt vol
        (fun j ↦ horizonWeightA0 (η s j) * FE s j + horizonWeightA1 (η s j) * Fvis s j)
        (FP s) area -
      fvConservativeUpdate neighbors U dt vol (FE s) (Fvis s) area) l (nhds 0) := by
  let C : ℝ := |dt| / |vol| * (∑ j ∈ neighbors, |area j|) * (2 * MF + MP)
  have hC_zero : Tendsto
      (fun s ↦ C * ((1 + minHorizonRatio neighbors hne (χi s) (η s)) *
        Real.exp (-minHorizonRatio neighbors hne (χi s) (η s)))) l (nhds 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ C * ((1 + x) * Real.exp (-x))) atTop (nhds 0) := by
      simpa using tendsto_one_add_mul_exp_neg_atTop.const_mul C
    exact hmul.comp hχ_top
  refine squeeze_zero_norm' ?_ hC_zero
  filter_upwards [hχ_top.eventually (eventually_ge_atTop 0), hFE, hFvis, hFP] with
    s hχ_nn hFE_s hFvis_s hFP_s
  rw [Real.norm_eq_abs]
  exact asymptotic_preserving_continuum_update hne U dt vol (FE s) (Fvis s) (FP s) area (η s)
    hχ_nn hMP hFE_s hFvis_s hFP_s

/-- Collisionless suppression bound for the $S_N$ upwind interfacial particle flux
(`wpd.tex`, Eq. `(eq:sn_particle_flux)` and Proof of Theorem 1, line 965): when the reconstructed
left and right particle states at interface $(i, j)$ satisfy
$|\mathcal{P}_{ij,k}^{L/R}| \le C_P \beta_i = C_P e^{-\chi_i}$, `snParticleFlux` is bounded by
$\bigl(\sum_k |\omega_k \psi_k (\boldsymbol{\xi}_k \cdot \boldsymbol{n}_{ij})| C_P\bigr)\beta_i$. -/
theorem abs_snParticleFlux_le_of_collisionless {κ : Type*} (quadNodes : Finset κ)
    (ω normalVel ψ PL PR : κ → ℝ) {CP χi : ℝ}
    (hPL : ∀ k ∈ quadNodes, |PL k| ≤ CP * particleCollisionlessFactor χi)
    (hPR : ∀ k ∈ quadNodes, |PR k| ≤ CP * particleCollisionlessFactor χi) :
    |snParticleFlux quadNodes ω normalVel ψ PL PR| ≤
      (∑ k ∈ quadNodes, |ω k * ψ k * normalVel k| * CP) * particleCollisionlessFactor χi := by
  rw [snParticleFlux_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [upwindInterfacialFlux_def]
  by_cases hnv : 0 ≤ normalVel k
  · simp only [hnv, ↓reduceIte]
    have hrew : ω k * ψ k * (PL k * normalVel k) =
        (ω k * ψ k * normalVel k) * PL k := by ring
    rw [hrew, abs_mul]
    calc
      |ω k * ψ k * normalVel k| * |PL k| ≤
          |ω k * ψ k * normalVel k| * (CP * particleCollisionlessFactor χi) :=
        mul_le_mul_of_nonneg_left (hPL k hk) (abs_nonneg _)
      _ = |ω k * ψ k * normalVel k| * CP * particleCollisionlessFactor χi := by ring
  · simp only [hnv, ↓reduceIte]
    have hrew : ω k * ψ k * (PR k * normalVel k) =
        (ω k * ψ k * normalVel k) * PR k := by ring
    rw [hrew, abs_mul]
    calc
      |ω k * ψ k * normalVel k| * |PR k| ≤
          |ω k * ψ k * normalVel k| * (CP * particleCollisionlessFactor χi) :=
        mul_le_mul_of_nonneg_left (hPR k hk) (abs_nonneg _)
      _ = |ω k * ψ k * normalVel k| * CP * particleCollisionlessFactor χi := by ring

/-- **Theorem 1** (`thm:ap`, `wpd.tex` Eq. `(eq:ap_limit_update)` — Concrete GKS + $S_N$ wired
update): specialization of Theorem 1 directly to `fvConservativeUpdate` driven by the Section 3.1
velocity-moment wave flux `gksWaveFlux` and the Section 3.2 deterministic $S_N$ upwind particle
flux `snParticleFlux` on `EuclideanSpace ℝ (Fin d)`. -/
theorem asymptotic_preserving_gks_sn_update {d : ℕ} {ι κ : Type*}
    {neighbors : Finset ι} (hne : neighbors.Nonempty) (quadNodes : Finset κ)
    (U dt vol : ℝ) (area η τ : ι → ℝ)
    (nFace : ι → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (G0 aij atij : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (ω ψNode : κ → ℝ) (ξNode : κ → EuclideanSpace ℝ (Fin d))
    (PL PR : ι → κ → ℝ) {χi MF CP : ℝ}
    (hχStar : 0 ≤ minHorizonRatio neighbors hne χi η)
    (hCP : 0 ≤ CP)
    (hn : ∀ j ∈ neighbors, ‖nFace j‖ ≤ 1)
    (hG0_int : ∀ j ∈ neighbors,
      Integrable (fun ξ ↦ @inner ℝ _ _ ξ (nFace j) * ψ ξ * G0 j ξ) volume)
    (haij_int : ∀ j ∈ neighbors,
      Integrable (fun ξ ↦ @inner ℝ _ _ ξ (nFace j) * ψ ξ * (G0 j ξ * aij j ξ)) volume)
    (hatij_int : ∀ j ∈ neighbors,
      Integrable (fun ξ ↦ @inner ℝ _ _ ξ (nFace j) * ψ ξ * (G0 j ξ * atij j ξ)) volume)
    (hFE : ∀ j ∈ neighbors, |gksEulerFlux (nFace j) ψ (G0 j) (atij j) dt| ≤ MF)
    (hFvis : ∀ j ∈ neighbors, |gksViscousFlux (nFace j) ψ (G0 j) (aij j) (atij j) (τ j)| ≤ MF)
    (hPL : ∀ j ∈ neighbors, ∀ k ∈ quadNodes, |PL j k| ≤ CP * particleCollisionlessFactor χi)
    (hPR : ∀ j ∈ neighbors, ∀ k ∈ quadNodes, |PR j k| ≤ CP * particleCollisionlessFactor χi) :
    let χStar := minHorizonRatio neighbors hne χi η
    let MP := ∑ k ∈ quadNodes, |ω k * ψNode k| * ‖ξNode k‖ * CP
    |fvConservativeUpdate neighbors U dt vol
        (fun j ↦ gksWaveFlux (nFace j) ψ (G0 j) (aij j) (atij j) dt (η j) (τ j))
        (fun j ↦
          snParticleFlux quadNodes ω (fun k ↦ @inner ℝ _ _ (ξNode k) (nFace j)) ψNode
            (PL j) (PR j))
        area -
      fvConservativeUpdate neighbors U dt vol
        (fun j ↦ gksEulerFlux (nFace j) ψ (G0 j) (atij j) dt)
        (fun j ↦ gksViscousFlux (nFace j) ψ (G0 j) (aij j) (atij j) (τ j))
        area| ≤
      (|dt| / |vol| * (∑ j ∈ neighbors, |area j|) * (2 * MF + MP)) *
        ((1 + χStar) * Real.exp (-χStar)) := by
  intro χStar MP
  have hMP_nn : 0 ≤ MP :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hCP
  have hW_congr :
      fvConservativeUpdate neighbors U dt vol
        (fun j ↦ gksWaveFlux (nFace j) ψ (G0 j) (aij j) (atij j) dt (η j) (τ j))
        (fun j ↦
          snParticleFlux quadNodes ω (fun k ↦ @inner ℝ _ _ (ξNode k) (nFace j)) ψNode
            (PL j) (PR j))
        area =
      fvConservativeUpdate neighbors U dt vol
        (fun j ↦
          horizonWeightA0 (η j) * gksEulerFlux (nFace j) ψ (G0 j) (atij j) dt +
            horizonWeightA1 (η j) *
              gksViscousFlux (nFace j) ψ (G0 j) (aij j) (atij j) (τ j))
        (fun j ↦
          snParticleFlux quadNodes ω (fun k ↦ @inner ℝ _ _ (ξNode k) (nFace j)) ψNode
            (PL j) (PR j))
        area := by
    rw [fvConservativeUpdate_def, fvConservativeUpdate_def]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [gksWaveFlux_eq_euler_add_viscous (nFace j) ψ (G0 j) (aij j) (atij j) dt (η j) (τ j)
      (hG0_int j hj) (haij_int j hj) (hatij_int j hj)]
  rw [hW_congr]
  refine asymptotic_preserving_continuum_update hne U dt vol
    (fun j ↦ gksEulerFlux (nFace j) ψ (G0 j) (atij j) dt)
    (fun j ↦ gksViscousFlux (nFace j) ψ (G0 j) (aij j) (atij j) (τ j))
    (fun j ↦
      snParticleFlux quadNodes ω (fun k ↦ @inner ℝ _ _ (ξNode k) (nFace j)) ψNode
        (PL j) (PR j))
    area η hχStar hMP_nn hFE hFvis fun j hj ↦ ?_
  have hsn := abs_snParticleFlux_le_of_collisionless quadNodes ω
    (fun k ↦ @inner ℝ _ _ (ξNode k) (nFace j)) ψNode (PL j) (PR j) (hPL j hj) (hPR j hj)
  refine hsn.trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_) ?_)
  · rw [abs_mul]
    have hcs : |@inner ℝ _ _ (ξNode k) (nFace j)| ≤ ‖ξNode k‖ := by
      have h1 : |@inner ℝ _ _ (ξNode k) (nFace j)| ≤ ‖ξNode k‖ * ‖nFace j‖ := by
        simpa only [Real.norm_eq_abs] using @norm_inner_le_norm ℝ _ _ _ _ (ξNode k) (nFace j)
      exact h1.trans (by simpa using mul_le_mul_of_nonneg_left (hn j hj) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcs (abs_nonneg _)) hCP
  · rw [particleCollisionlessFactor_def]
    exact Real.exp_nonneg _

/-- **Theorem 1** (`thm:ap`, `wpd.tex` Eq. `(eq:ap_limit_update)` — Concrete GKS + $S_N$ limit):
as $\chi_i^\ast = \min(\chi_i, \min_{j \in N(i)} \eta_{ij}) \to \infty$, the WPD conservative
update constructed from `gksWaveFlux` and `snParticleFlux` converges to the Navier–Stokes GKS
finite-volume update. -/
theorem asymptotic_preserving_gks_sn_tendsto {α : Type*} {d : ℕ} {ι κ : Type*}
    {l : Filter α} {neighbors : Finset ι} (hne : neighbors.Nonempty) (quadNodes : Finset κ)
    (U dt vol : ℝ) (area : ι → ℝ) (η τ : α → ι → ℝ) (χi : α → ℝ)
    (nFace : ι → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (G0 aij atij : α → ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (ω ψNode : κ → ℝ) (ξNode : κ → EuclideanSpace ℝ (Fin d))
    (PL PR : α → ι → κ → ℝ) {MF CP : ℝ}
    (hCP : 0 ≤ CP)
    (hn : ∀ j ∈ neighbors, ‖nFace j‖ ≤ 1)
    (hχ_top : Tendsto (fun s ↦ minHorizonRatio neighbors hne (χi s) (η s)) l atTop)
    (hG0_int : ∀ᶠ s in l, ∀ j ∈ neighbors,
      Integrable (fun ξ ↦ @inner ℝ _ _ ξ (nFace j) * ψ ξ * G0 s j ξ) volume)
    (haij_int : ∀ᶠ s in l, ∀ j ∈ neighbors,
      Integrable (fun ξ ↦ @inner ℝ _ _ ξ (nFace j) * ψ ξ * (G0 s j ξ * aij s j ξ)) volume)
    (hatij_int : ∀ᶠ s in l, ∀ j ∈ neighbors,
      Integrable (fun ξ ↦ @inner ℝ _ _ ξ (nFace j) * ψ ξ * (G0 s j ξ * atij s j ξ)) volume)
    (hFE : ∀ᶠ s in l, ∀ j ∈ neighbors,
      |gksEulerFlux (nFace j) ψ (G0 s j) (atij s j) dt| ≤ MF)
    (hFvis : ∀ᶠ s in l, ∀ j ∈ neighbors,
      |gksViscousFlux (nFace j) ψ (G0 s j) (aij s j) (atij s j) (τ s j)| ≤ MF)
    (hPL : ∀ᶠ s in l, ∀ j ∈ neighbors, ∀ k ∈ quadNodes,
      |PL s j k| ≤ CP * particleCollisionlessFactor (χi s))
    (hPR : ∀ᶠ s in l, ∀ j ∈ neighbors, ∀ k ∈ quadNodes,
      |PR s j k| ≤ CP * particleCollisionlessFactor (χi s)) :
    Tendsto (fun s ↦
      fvConservativeUpdate neighbors U dt vol
        (fun j ↦ gksWaveFlux (nFace j) ψ (G0 s j) (aij s j) (atij s j) dt (η s j) (τ s j))
        (fun j ↦
          snParticleFlux quadNodes ω (fun k ↦ @inner ℝ _ _ (ξNode k) (nFace j)) ψNode
            (PL s j) (PR s j))
        area -
      fvConservativeUpdate neighbors U dt vol
        (fun j ↦ gksEulerFlux (nFace j) ψ (G0 s j) (atij s j) dt)
        (fun j ↦ gksViscousFlux (nFace j) ψ (G0 s j) (aij s j) (atij s j) (τ s j))
        area) l (nhds 0) := by
  let MP : ℝ := ∑ k ∈ quadNodes, |ω k * ψNode k| * ‖ξNode k‖ * CP
  let C : ℝ := |dt| / |vol| * (∑ j ∈ neighbors, |area j|) * (2 * MF + MP)
  have hC_zero : Tendsto
      (fun s ↦ C * ((1 + minHorizonRatio neighbors hne (χi s) (η s)) *
        Real.exp (-minHorizonRatio neighbors hne (χi s) (η s)))) l (nhds 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ C * ((1 + x) * Real.exp (-x))) atTop (nhds 0) := by
      simpa using tendsto_one_add_mul_exp_neg_atTop.const_mul C
    exact hmul.comp hχ_top
  refine squeeze_zero_norm' ?_ hC_zero
  filter_upwards [hχ_top.eventually (eventually_ge_atTop 0),
    hG0_int, haij_int, hatij_int, hFE, hFvis, hPL, hPR] with
    s hχ_nn hG0_s haij_s hatij_s hFE_s hFvis_s hPL_s hPR_s
  rw [Real.norm_eq_abs]
  exact asymptotic_preserving_gks_sn_update hne quadNodes U dt vol area (η s) (τ s)
    nFace ψ (G0 s) (aij s) (atij s) ω ψNode ξNode (PL s) (PR s)
    hχ_nn hCP hn hG0_s haij_s hatij_s hFE_s hFvis_s hPL_s hPR_s

end ContinuumLimit

section RarefiedLimit

private lemma abs_exp_neg_sub_one_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.exp (-t) - 1| ≤ 2 * |t| := by
  rw [abs_le] at ht ⊢
  have hlow : -t ≤ Real.exp (-t) - 1 := by
    linarith [Real.add_one_le_exp (-t)]
  have hpos1 : 0 < 1 + t := by linarith
  have hexp_inv : Real.exp (-t) ≤ (1 + t)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos1 (by linarith [Real.add_one_le_exp t])
  constructor
  · have : -2 * |t| ≤ -t := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]; linarith
    linarith
  · have hdiv_eq : (1 + t)⁻¹ - 1 = -t / (1 + t) := by
      field_simp
      ring
    have hup : -t / (1 + t) ≤ 2 * |t| := by
      rw [div_le_iff₀ hpos1]
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
        nlinarith
      · rw [abs_of_nonpos h]
        nlinarith
    linarith

/-- Quadratic Taylor remainder bound $\left|\mathcal{A}_0(\eta) - \eta\right| \le 2\eta^2$
for $|\eta| \le \frac{1}{2}$ (`wpd.tex`, Proposition 2). -/
theorem abs_horizonWeightA0_sub_le {η : ℝ} (hη : |η| ≤ 1 / 2) :
    |horizonWeightA0 η - η| ≤ 2 * η ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) η,
      HasDerivAt (fun u : ℝ ↦ Real.exp (-u) + u - 1) (-(Real.exp (-t) - 1)) t := by
    intro t _
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    convert (hexp.add (hasDerivAt_id t)).sub_const (1 : ℝ) using 1
    · ext u; simp only [Pi.add_apply, id_eq]
    · ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ -(Real.exp (-t) - 1)) volume 0 η := by
    have hcont : Continuous (fun t : ℝ ↦ -(Real.exp (-t) - 1)) := by fun_prop
    exact hcont.intervalIntegrable 0 η
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [neg_zero, Real.exp_zero, add_zero, sub_self] at hftc
  have hrew : |horizonWeightA0 η - η| = |∫ t in (0 : ℝ)..η, -(Real.exp (-t) - 1)| := by
    rw [hftc, horizonWeightA0_def, ← abs_neg]
    congr 1
    ring
  rw [hrew, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) η, ‖-(Real.exp (-t) - 1)‖ ≤ 2 * |η| := by
    intro t ht
    rw [Real.norm_eq_abs, abs_neg]
    have ht_le : |t| ≤ |η| := by
      rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1, abs_of_pos (h1.trans_le h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (le_of_lt (lt_of_lt_of_le h1 h2))]; linarith
    exact (abs_exp_neg_sub_one_le (ht_le.trans hη)).trans
      (mul_le_mul_of_nonneg_left ht_le (by norm_num))
  calc
    ‖∫ t in (0 : ℝ)..η, -(Real.exp (-t) - 1)‖ ≤ (2 * |η|) * |η - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = 2 * η ^ 2 := by
      rw [sub_zero, mul_assoc, ← sq, sq_abs]

/-- Cubic Taylor remainder bound $\left|\mathcal{A}_1(\eta) - \frac{1}{2}\eta^2\right|
\le 2|\eta|^3$ for $|\eta| \le \frac{1}{2}$ (`wpd.tex`, Proposition 2). -/
theorem abs_horizonWeightA1_sub_le {η : ℝ} (hη : |η| ≤ 1 / 2) :
    |horizonWeightA1 η - (1 / 2 : ℝ) * η ^ 2| ≤ 2 * |η| ^ 3 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) η,
      HasDerivAt (fun u : ℝ ↦ horizonWeightA1 u - (1 / 2 : ℝ) * u ^ 2)
        (t * (Real.exp (-t) - 1)) t := by
    intro t _
    have hA1 : HasDerivAt horizonWeightA1 (t * Real.exp (-t)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub (hlin.mul hexp)
      convert hsub using 1
      · ext u; exact horizonWeightA1_def u
      · ring
    have hquad : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) t t := by
      convert (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (1 / 2 : ℝ)) using 1
      · ext u; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring
    convert hA1.sub hquad using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * (Real.exp (-t) - 1)) volume 0 η := by
    have hcont : Continuous (fun t : ℝ ↦ t * (Real.exp (-t) - 1)) := by fun_prop
    exact hcont.intervalIntegrable 0 η
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [horizonWeightA1_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_self, sub_zero] at hftc
  rw [← hftc, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) η, ‖t * (Real.exp (-t) - 1)‖ ≤ 2 * |η| ^ 2 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul]
    have ht_le : |t| ≤ |η| := by
      rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1, abs_of_pos (h1.trans_le h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (le_of_lt (lt_of_lt_of_le h1 h2))]; linarith
    have he1 := abs_exp_neg_sub_one_le (ht_le.trans hη)
    calc
      |t| * |Real.exp (-t) - 1| ≤ |η| * (2 * |η|) :=
        mul_le_mul ht_le (he1.trans (mul_le_mul_of_nonneg_left ht_le (by norm_num)))
          (abs_nonneg _) (abs_nonneg _)
      _ = 2 * |η| ^ 2 := by ring
  calc
    ‖∫ t in (0 : ℝ)..η, t * (Real.exp (-t) - 1)‖ ≤ (2 * |η| ^ 2) * |η - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = 2 * |η| ^ 3 := by
      rw [sub_zero]
      ring

/-- Total interfacial numerical flux $\mathbf{F}_{ij} = \mathbf{F}_{\mathcal{W},ij} +
\mathbf{F}_{\mathcal{P},ij}$ (`wpd.tex`, Eqs. `(eq:fv_update_total)` and
`(eq:rarefied_limit_flux)`). -/
def totalInterfaceFlux (FW FP : ℝ) : ℝ :=
  FW + FP

theorem totalInterfaceFlux_def (FW FP : ℝ) : totalInterfaceFlux FW FP = FW + FP := by
  unfold totalInterfaceFlux; rfl

/-- **Proposition 2** (`prop:rarefied_consistency`, `wpd.tex` Eq. `(eq:rarefied_limit_flux)`):
along any filter $l \le \mathcal{N}(0)$ (including the physical one-sided rarefied limit
$\mathcal{N}_{>0}(0)$ where $\eta_{ij}, \chi_i \to 0^+$ as well as $\mathcal{N}(0)$), for any
bounded GKS Euler and viscous fluxes
$\mathbf{F}_{\mathrm{E},ij}(\eta_{ij}), \mathbf{F}_{\mathrm{vis},ij}(\eta_{ij}) = \mathcal{O}_l(1)$
and particle flux $\mathbf{F}_{\mathcal{P},ij}(\eta_{ij})$,
1. $\mathcal{A}_{0,ij} = \eta_{ij} + \mathcal{O}_l(\eta_{ij}^2)$,
2. $\mathcal{A}_{1,ij} = \frac{1}{2}\eta_{ij}^2 + \mathcal{O}_l(\eta_{ij}^3)$,
3. $\mathbf{F}_{ij} = \mathbf{F}_{\mathcal{P},ij} + \mathcal{O}_l(\eta_{ij})$, and
4. $\beta_i = e^{-\chi_i} = 1 + \mathcal{O}_l(\chi_i)$ and $\beta_i \to 1$. -/
theorem rarefied_limit_consistency {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    {FE Fvis : ℝ → ℝ} (FP : ℝ → ℝ)
    (hFE : FE =O[l] (1 : ℝ → ℝ))
    (hFvis : Fvis =O[l] (1 : ℝ → ℝ)) :
    ((fun η : ℝ ↦ horizonWeightA0 η - η) =O[l] fun η : ℝ ↦ η ^ 2) ∧
    ((fun η : ℝ ↦ horizonWeightA1 η - (1 / 2 : ℝ) * η ^ 2) =O[l] fun η : ℝ ↦ η ^ 3) ∧
    ((fun η : ℝ ↦
        totalInterfaceFlux
          (horizonWeightA0 η * FE η + horizonWeightA1 η * Fvis η) (FP η) - FP η)
      =O[l] fun η : ℝ ↦ η) ∧
    ((fun χ : ℝ ↦ particleCollisionlessFactor χ - 1) =O[l] fun χ : ℝ ↦ χ) ∧
    Tendsto particleCollisionlessFactor l (nhds 1) := by
  have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ l :=
    hl (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hball] with η hη
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    calc
      |horizonWeightA0 η - η| ≤ 2 * η ^ 2 := abs_horizonWeightA0_sub_le (le_of_lt hη)
      _ = 2 * |η| ^ 2 := by rw [sq_abs]
  · rw [isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hball] with η hη
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    exact abs_horizonWeightA1_sub_le (le_of_lt hη)
  · obtain ⟨CE, hCE⟩ := isBigO_iff.mp hFE
    obtain ⟨Cvis, hCvis⟩ := isBigO_iff.mp hFvis
    let ME : ℝ := max CE 0
    let Mvis : ℝ := max Cvis 0
    have hME_nn : 0 ≤ ME := le_max_right CE 0
    have hMvis_nn : 0 ≤ Mvis := le_max_right Cvis 0
    rw [isBigO_iff]
    refine ⟨2 * ME + Mvis, ?_⟩
    filter_upwards [hball, hCE, hCvis] with η hη hFE_η hFvis_η
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη
    have hη_le : |η| ≤ 1 / 2 := le_of_lt hη
    have hFE_le : |FE η| ≤ ME := by
      simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hFE_η
      exact hFE_η.trans (le_max_left CE 0)
    have hFvis_le : |Fvis η| ≤ Mvis := by
      simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hFvis_η
      exact hFvis_η.trans (le_max_left Cvis 0)
    have hA0 : |horizonWeightA0 η| ≤ 2 * |η| := by
      have h0 := abs_horizonWeightA0_sub_le hη_le
      have htri := abs_sub_abs_le_abs_sub (horizonWeightA0 η) η
      have hsq : 2 * η ^ 2 ≤ |η| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg η]
      linarith
    have hA1 : |horizonWeightA1 η| ≤ |η| := by
      have h1 := abs_horizonWeightA1_sub_le hη_le
      have htri := abs_sub_abs_le_abs_sub (horizonWeightA1 η) ((1 / 2 : ℝ) * η ^ 2)
      have habs_quad : |(1 / 2 : ℝ) * η ^ 2| = (1 / 2 : ℝ) * η ^ 2 :=
        abs_of_nonneg (by positivity)
      have hq1 : (1 / 2 : ℝ) * η ^ 2 ≤ (1 / 4 : ℝ) * |η| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg η]
      have hsq : |η| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg η]
      have hq2 : 2 * |η| ^ 3 ≤ (1 / 2 : ℝ) * |η| := by
        have hcube : |η| ^ 3 = |η| ^ 2 * |η| := by ring
        rw [hcube]
        nlinarith [abs_nonneg η]
      linarith [abs_nonneg η]
    rw [totalInterfaceFlux_def, Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_right]
    calc
      |horizonWeightA0 η * FE η + horizonWeightA1 η * Fvis η| ≤
          |horizonWeightA0 η * FE η| + |horizonWeightA1 η * Fvis η| := abs_add_le _ _
      _ = |horizonWeightA0 η| * |FE η| + |horizonWeightA1 η| * |Fvis η| := by
          rw [abs_mul, abs_mul]
      _ ≤ (2 * |η|) * ME + |η| * Mvis := add_le_add
          (mul_le_mul hA0 hFE_le (abs_nonneg _) (by positivity))
          (mul_le_mul hA1 hFvis_le (abs_nonneg _) (abs_nonneg _))
      _ = (2 * ME + Mvis) * |η| := by ring
  · rw [isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hball] with χ hχ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hχ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, particleCollisionlessFactor_def]
    exact abs_exp_neg_sub_one_le (le_of_lt hχ)
  · have hcont : Continuous particleCollisionlessFactor := by
      unfold particleCollisionlessFactor; fun_prop
    have ht0 : Tendsto particleCollisionlessFactor (𝓝 0) (nhds 1) := by
      simpa [particleCollisionlessFactor] using hcont.tendsto 0
    exact ht0.mono_left hl

/-- **Proposition 2** (`prop:rarefied_consistency`, `wpd.tex` Eq. `(eq:rarefied_limit_flux)` —
Wired `gksWaveFlux` formulation): along any filter $l \le \mathcal{N}(0)$ (such as
$\eta_{ij} \to 0^+$ along `𝓝[>] 0`), when `gksEulerFlux` and `gksViscousFlux` are
$\mathcal{O}_l(1)$, the total interface flux `totalInterfaceFlux (gksWaveFlux ...) (FP η)`
satisfies $\mathbf{F}_{ij} - \mathbf{F}_{\mathcal{P},ij} = \mathcal{O}_l(\eta_{ij})$. -/
theorem rarefied_limit_gks_consistency {d : ℕ} {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    (n : EuclideanSpace ℝ (Fin d)) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (G0 aij atij : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (dt : ℝ) (τ FP : ℝ → ℝ)
    (hG0_int : ∀ᶠ η in l,
      Integrable (fun ξ ↦ @inner ℝ _ _ ξ n * ψ ξ * G0 η ξ) volume)
    (haij_int : ∀ᶠ η in l,
      Integrable (fun ξ ↦ @inner ℝ _ _ ξ n * ψ ξ * (G0 η ξ * aij η ξ)) volume)
    (hatij_int : ∀ᶠ η in l,
      Integrable (fun ξ ↦ @inner ℝ _ _ ξ n * ψ ξ * (G0 η ξ * atij η ξ)) volume)
    (hFE : (fun η ↦ gksEulerFlux n ψ (G0 η) (atij η) dt) =O[l] (1 : ℝ → ℝ))
    (hFvis : (fun η ↦ gksViscousFlux n ψ (G0 η) (aij η) (atij η) (τ η)) =O[l] (1 : ℝ → ℝ)) :
    (fun η : ℝ ↦
      totalInterfaceFlux
        (gksWaveFlux n ψ (G0 η) (aij η) (atij η) dt η (τ η)) (FP η) - FP η)
      =O[l] fun η : ℝ ↦ η := by
  have hmain := (rarefied_limit_consistency hl FP hFE hFvis).2.2.1
  obtain ⟨C, hC⟩ := isBigO_iff.mp hmain
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hC, hG0_int, haij_int, hatij_int] with η hC_η hG0_η haij_η hatij_η
  rw [gksWaveFlux_eq_euler_add_viscous n ψ (G0 η) (aij η) (atij η) dt η (τ η)
    hG0_η haij_η hatij_η]
  exact hC_η

end RarefiedLimit

section RegimeAdaptiveScaling

/-- **Theorem 2** (`thm:ra`, `wpd.tex` Eq. `(eq:beta_monotonicity)` — Derivative):
$\frac{\partial \beta_i}{\partial \chi_i} = -e^{-\chi_i} < 0$. -/
theorem hasDerivAt_particleCollisionlessFactor (χ : ℝ) :
    HasDerivAt particleCollisionlessFactor (-Real.exp (-χ)) χ := by
  have h : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-χ)) χ := by
    simpa using (hasDerivAt_id χ).neg.exp
  exact h

/-- **Theorem 2** (`thm:ra`, `wpd.tex` Eq. `(eq:beta_monotonicity)` — Strict decrease):
$\frac{\partial \beta_i}{\partial \chi_i} < 0$ and $\beta_i$ is strictly decreasing in $\chi_i$. -/
theorem deriv_particleCollisionlessFactor_neg (χ : ℝ) :
    deriv particleCollisionlessFactor χ < 0 := by
  rw [(hasDerivAt_particleCollisionlessFactor χ).deriv]
  exact neg_lt_zero.mpr (Real.exp_pos _)

theorem strictAnti_particleCollisionlessFactor :
    StrictAnti particleCollisionlessFactor := by
  have _hdiff : Differentiable ℝ particleCollisionlessFactor :=
    fun χ ↦ (hasDerivAt_particleCollisionlessFactor χ).differentiableAt
  exact fun _ _ hab ↦ strictAnti_of_deriv_neg deriv_particleCollisionlessFactor_neg hab

/-- Equilibrium expected number of transported Monte Carlo particles in cell $i$
(`wpd.tex`, Eq. `(eq:expected_particle_number)`):
$$\mathbb{E}[N_i] = \frac{\rho_i |\Omega_i|}{m_p} e^{-\mathcal{T}_i / \tau_i}.$$ -/
noncomputable def expectedParticleCount (ρ vol mp T τ : ℝ) : ℝ :=
  (ρ * vol / mp) * particleCollisionlessFactor (cellHorizonRatio T τ)

/-- **Theorem 2** (`thm:ra`, `wpd.tex` Eq. `(eq:expected_particle_number)` — Equilibrium
derivation): for a uniform Maxwellian state $\mathcal{M}_{\rho, \boldsymbol{u}, RT}$ ($RT > 0$),
positive relaxation time $\tau > 0$, cell volume $|\Omega_i|$, and positive reference particle
weight $m_p > 0$, `expectedParticleCount` equals the cell particle-phase mass
$\langle \mathcal{P}_{\mathcal{T}}\rangle |\Omega_i|$ divided by $m_p$. -/
theorem expectedParticleCount_eq_equilibrium_particle_mass {d : ℕ}
    (ρ vol T : ℝ) {mp τ : ℝ} (hmp : 0 < mp) (hτ : 0 < τ)
    (u : EuclideanSpace ℝ (Fin d)) {RT : ℝ} (hRT : 0 < RT)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    expectedParticleCount ρ vol mp T τ =
      (massDensity (fun ξ ↦
        particleOperator (fun _ v _ ↦ globalMaxwellian ρ u RT v)
          (fun _ _ ↦ τ) (fun _ _ _ ↦ T) x ξ t) * vol) / mp := by
  have hpt : (fun ξ ↦
      particleOperator (fun _ v _ ↦ globalMaxwellian ρ u RT v)
        (fun _ _ ↦ τ) (fun _ _ _ ↦ T) x ξ t) =
      fun ξ ↦ (1 - horizonWeightA0 (T / τ)) * globalMaxwellian ρ u RT ξ := by
    ext ξ
    exact uniform_equilibrium_particle_fraction
      (globalMaxwellian ρ u RT) hτ (fun _ _ _ ↦ T) x ξ t
  rw [eq_div_iff (ne_of_gt hmp), hpt, massDensity_const_mul, one_sub_horizonWeightA0,
    massDensity_globalMaxwellian ρ u hRT]
  unfold expectedParticleCount particleCollisionlessFactor cellHorizonRatio
  have hcancel : ρ * vol / mp * mp = ρ * vol := div_mul_cancel₀ (ρ * vol) (ne_of_gt hmp)
  calc
    ρ * vol / mp * Real.exp (-(T / τ)) * mp
        = (ρ * vol / mp * mp) * Real.exp (-(T / τ)) := by ring
    _ = ρ * vol * Real.exp (-(T / τ)) := by rw [hcancel]
    _ = Real.exp (-(T / τ)) * ρ * vol := by ring

/-- **Theorem 2** (`thm:ra`, `wpd.tex` Eqs. `(eq:beta_monotonicity)` &
`(eq:expected_particle_number)`): `expectedParticleCount` decreases strictly as the local
horizon-to-relaxation ratio $\chi_i = \mathcal{T}_i / \tau_i$ increases ($\mathcal{T}_1 \tau_2 <
\mathcal{T}_2 \tau_1$ with $\tau_1, \tau_2 > 0$), for positive density $\rho > 0$, cell volume
$|\Omega_i| > 0$, and reference particle weight $m_p > 0$. -/
theorem expectedParticleCount_strictAnti {ρ vol mp T1 τ1 T2 τ2 : ℝ}
    (hρ : 0 < ρ) (hvol : 0 < vol) (hmp : 0 < mp)
    (hτ1 : 0 < τ1) (hτ2 : 0 < τ2)
    (hlt : T1 * τ2 < T2 * τ1) :
    expectedParticleCount ρ vol mp T2 τ2 < expectedParticleCount ρ vol mp T1 τ1 := by
  unfold expectedParticleCount cellHorizonRatio
  have hscale : 0 < ρ * vol / mp := div_pos (mul_pos hρ hvol) hmp
  have hdiv : T1 / τ1 < T2 / τ2 := (div_lt_div_iff₀ hτ1 hτ2).mpr hlt
  exact mul_lt_mul_of_pos_left (strictAnti_particleCollisionlessFactor hdiv) hscale

/-- Specialization of `expectedParticleCount_strictAnti` to fixed relaxation time $\tau > 0$ and
increasing local horizon $\mathcal{T}_1 < \mathcal{T}_2$ (`wpd.tex`, Theorem 2). -/
theorem expectedParticleCount_strictAnti_horizon {ρ vol mp T1 T2 τ : ℝ}
    (hρ : 0 < ρ) (hvol : 0 < vol) (hmp : 0 < mp) (hτ : 0 < τ) (hT : T1 < T2) :
    expectedParticleCount ρ vol mp T2 τ < expectedParticleCount ρ vol mp T1 τ :=
  expectedParticleCount_strictAnti hρ hvol hmp hτ hτ (mul_lt_mul_of_pos_right hT hτ)

/-- Strict positivity and exponential decay $\mathbb{E}[N_i] \to 0$ as $\mathcal{T}_i \to \infty$
for positive physical parameters $\rho, |\Omega_i|, m_p, \tau_i > 0$
(`wpd.tex`, Proof of Theorem 2). -/
theorem tendsto_expectedParticleCount_atTop {ρ vol mp τ : ℝ}
    (hρ : 0 < ρ) (hvol : 0 < vol) (hmp : 0 < mp) (hτ : 0 < τ) :
    (∀ T : ℝ, 0 < expectedParticleCount ρ vol mp T τ) ∧
      Tendsto (fun T : ℝ ↦ expectedParticleCount ρ vol mp T τ) atTop (nhds 0) := by
  refine ⟨fun T ↦ ?_, ?_⟩
  · unfold expectedParticleCount particleCollisionlessFactor
    exact mul_pos (div_pos (mul_pos hρ hvol) hmp) (Real.exp_pos _)
  · unfold expectedParticleCount particleCollisionlessFactor cellHorizonRatio
    have hdiv : Tendsto (fun T : ℝ ↦ T / τ) atTop atTop :=
      tendsto_id.atTop_div_const hτ
    have hexp : Tendsto (fun χ : ℝ ↦ Real.exp (-χ)) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    simpa using (hexp.comp hdiv).const_mul (ρ * vol / mp)

/-- Global time-step particle fraction $\beta_i^g = \exp(-\mathrm{CFL}_l \Delta t_{\min} / \tau_i)$
(`wpd.tex`, Proposition 3). -/
noncomputable def betaGlobal (cflL dtMin τ : ℝ) : ℝ :=
  particleCollisionlessFactor (cflL * dtMin / τ)

/-- Cell-local horizon particle fraction
$\beta_i^l = \exp(-\mathrm{CFL}_l \Delta t_{i,\mathrm{loc}} / \tau_i)$
(`wpd.tex`, Proposition 3). -/
noncomputable def betaLocal (cflL dtLoc τ : ℝ) : ℝ :=
  particleCollisionlessFactor (cflL * dtLoc / τ)

/-- **Proposition 3** (`prop:local_horizon_reduction`, `wpd.tex` Eq. `(eq:local_vs_global_beta)`):
for $\mathrm{CFL}_l \ge 0$, $\tau_i > 0$, and $\Delta t_{i,\mathrm{loc}} \ge \Delta t_{\min}$,
$$\beta_i^l \le \beta_i^g,
\qquad
\frac{\beta_i^l}{\beta_i^g}
= \exp\left[-\frac{\mathrm{CFL}_l(\Delta t_{i,\mathrm{loc}} - \Delta t_{\min})}{\tau_i}\right]
\le 1.$$ -/
theorem local_horizon_reduction {cflL dtMin dtLoc τ : ℝ}
    (hcfl : 0 ≤ cflL) (hτ : 0 < τ) (hdt : dtMin ≤ dtLoc) :
    betaLocal cflL dtLoc τ ≤ betaGlobal cflL dtMin τ ∧
      betaLocal cflL dtLoc τ / betaGlobal cflL dtMin τ =
        Real.exp (-(cflL * (dtLoc - dtMin) / τ)) ∧
      betaLocal cflL dtLoc τ / betaGlobal cflL dtMin τ ≤ 1 := by
  have hratio_le : cflL * dtMin / τ ≤ cflL * dtLoc / τ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdt hcfl) (le_of_lt hτ)
  have hbeta_le : betaLocal cflL dtLoc τ ≤ betaGlobal cflL dtMin τ := by
    unfold betaLocal betaGlobal particleCollisionlessFactor
    exact Real.exp_le_exp.mpr (neg_le_neg hratio_le)
  have hquot : betaLocal cflL dtLoc τ / betaGlobal cflL dtMin τ =
      Real.exp (-(cflL * (dtLoc - dtMin) / τ)) := by
    unfold betaLocal betaGlobal particleCollisionlessFactor
    rw [← Real.exp_sub]
    congr 1
    ring
  have hquot_le_one : betaLocal cflL dtLoc τ / betaGlobal cflL dtMin τ ≤ 1 := by
    rw [hquot, Real.exp_le_one_iff]
    have hnum : 0 ≤ cflL * (dtLoc - dtMin) := mul_nonneg hcfl (sub_nonneg.mpr hdt)
    exact neg_nonpos.mpr (div_nonneg hnum (le_of_lt hτ))
  exact ⟨hbeta_le, hquot, hquot_le_one⟩

/-- **Proposition 3** (`prop:local_horizon_reduction` — Finite-mesh formulation): on any nonempty
finite mesh `cells` with global minimum time step $\Delta t_{\min} = \min_{j \in \text{cells}}
\Delta t_{j,\mathrm{loc}}$, every cell $i \in \text{cells}$ with $\tau_i > 0$ satisfies
Eq. `(eq:local_vs_global_beta)`. -/
theorem local_horizon_reduction_mesh {ι : Type*} {cells : Finset ι} (hne : cells.Nonempty)
    {cflL : ℝ} (hcfl : 0 ≤ cflL) (dtLoc τ : ι → ℝ) {i : ι} (hi : i ∈ cells) (hτ : 0 < τ i) :
    let dtMin := cells.inf' hne dtLoc
    betaLocal cflL (dtLoc i) (τ i) ≤ betaGlobal cflL dtMin (τ i) ∧
      betaLocal cflL (dtLoc i) (τ i) / betaGlobal cflL dtMin (τ i) =
        Real.exp (-(cflL * (dtLoc i - dtMin) / τ i)) ∧
      betaLocal cflL (dtLoc i) (τ i) / betaGlobal cflL dtMin (τ i) ≤ 1 := by
  exact local_horizon_reduction hcfl hτ (Finset.inf'_le dtLoc hi)

/-- Concrete non-degenerate two-cell nonuniform 1D mesh instantiation verifying joint non-vacuity
of the local-horizon reduction (`prop:local_horizon_reduction`) and strict particle reduction
(`thm:ra`): a fine cell of width $\Delta x_0 = 1/10$ and a coarse cell of width $\Delta x_1 = 1$,
each with two faces of unit area, characteristic speed $|u| + a = 1$, $\mathrm{CFL}_l = 1$, and
$\tau = 1/10$, yield $\Delta t_{0,\mathrm{loc}} = 1/20$, $\Delta t_{1,\mathrm{loc}} = 1/2$,
$\Delta t_{\min} = \min(\Delta t_0, \Delta t_1) = 1/20$, and strictly smaller active particle
fraction $\beta_1^l = e^{-5} < e^{-1/2} = \beta_1^g$ in the coarse cell. -/
theorem nonuniform_two_cell_witness :
    let dtLoc : Fin 2 → ℝ := fun i ↦
      localEvolutionTime (Finset.univ : Finset (Fin 2)) (if i = 0 then (1 / 10 : ℝ) else 1)
        (fun _ ↦ 1) (fun _ ↦ 1) 0
    let dtMin := (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty dtLoc
    dtLoc 0 = 1 / 20 ∧ dtLoc 1 = 1 / 2 ∧ dtMin = 1 / 20 ∧
      betaLocal 1 (dtLoc 1) (1 / 10) < betaGlobal 1 dtMin (1 / 10) ∧
      betaLocal 1 (dtLoc 1) (1 / 10) / betaGlobal 1 dtMin (1 / 10) = Real.exp (-(9 / 2)) := by
  intro dtLoc dtMin
  have hdt0 : dtLoc 0 = 1 / 20 := by
    dsimp only [dtLoc]
    simp only [↓reduceIte, localEvolutionTime_def, Fin.sum_univ_two]
    norm_num
  have hdt1 : dtLoc 1 = 1 / 2 := by
    dsimp only [dtLoc]
    simp only [Fin.reduceEq, ↓reduceIte, localEvolutionTime_def, Fin.sum_univ_two]
    norm_num
  have hmin : dtMin = 1 / 20 := by
    apply le_antisymm
    · exact (Finset.inf'_le dtLoc (Finset.mem_univ (0 : Fin 2))).trans_eq hdt0
    · refine Finset.le_inf' Finset.univ_nonempty dtLoc fun i _ ↦ ?_
      fin_cases i
      · change 1 / 20 ≤ dtLoc 0; rw [hdt0]
      · change 1 / 20 ≤ dtLoc 1; rw [hdt1]; norm_num
  rw [hdt0, hdt1, hmin]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · unfold betaLocal betaGlobal particleCollisionlessFactor
    apply Real.exp_lt_exp.mpr
    norm_num
  · have hred := (local_horizon_reduction (cflL := 1) (dtMin := 1 / 20)
      (dtLoc := 1 / 2) (τ := 1 / 10) (by norm_num) (by norm_num) (by norm_num)).2.1
    rw [hred]
    congr 1
    norm_num

end RegimeAdaptiveScaling

end Papers.arxiv_2606_26915
