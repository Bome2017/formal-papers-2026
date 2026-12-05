module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Solvability of a class of integro-differential equations with Laplace and bi-Laplace
   operators", arXiv:2603.07804, https://arxiv.org/abs/2603.07804v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_07804/README.md.
-/

public import Papers.arxiv_2603_07804.LinearPoisson
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Existence and Uniqueness of Perturbed Solutions (`Theorem 1.3`)

This module formalizes Section 1 (`Assumption 1.1`, `Theorem 1.3`) and Section 2 of Vitali Vougalter
and Vitaly Volpert, *"Solvability of a class of integro-differential equations with Laplace and
bi-Laplace operators"* (`arXiv:2603.07804v1`), proved under standard Lean axioms.

## Main declarations

* `IsAdmissibleSourceAndKernel`: `Assumption 1.1` on the spatial dimension $5 \le d \le 7$,
  source $f \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$, and kernel
  $\mathcal{K} \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$.
* `unperturbedSol`, `unperturbedSol_ne_zero`: the unique nontrivial unperturbed solution
  $u_0 \in H^4(\mathbb{R}^d)$ solving $[-\Delta + \Delta^2] u_0 = f$.
* `sobolevBall`, `nonlinearityInterval`, `IsStationarySol`, `IsPerturbativeSol`, `IsAuxSol`,
  `auxMap`, `epsMax`: the closed ball $B_\rho$, target interval $I$,
  stationary, perturbative, and auxiliary
  equations, the fixed-point operator $t_g : H^4(\mathbb{R}^d) \to H^4(\mathbb{R}^d)$, and the
  parameter threshold $\varepsilon_{\max}(\rho)$.
* `theorem_1_3_existence_unique_perturbedSol`, `perturbedSol`, `resultingSol`,
  `resultingSol_isStationarySol`, `resultingSol_ne_zero`, `tendsto_perturbedSol_norm_zero`:
  `Theorem 1.3`, existence and uniqueness of $u_p \in B_\rho$, nontriviality of $u = u_0 + u_p$,
  and convergence $\|u_p\|_{H^4(\mathbb{R}^d)} \to 0$ as $\varepsilon \to 0^+$.
-/

public section
noncomputable section

namespace Papers.arxiv_2603_07804

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal FourierTransform InnerProductSpace Convolution Laplacian
  TemperedDistribution Topology

/-! ### 1. Assumption 1.1, unperturbed solution $u_0$, and ball $B_\rho$ -/

section SetupDefinitions

/-- `Assumption 1.1`: $5 \le d \le 7$, $f \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ is
nontrivial, and $\mathcal{K} \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ does not vanish
identically on $\mathbb{R}^d$. -/
structure IsAdmissibleSourceAndKernel (d : ℕ)
    (f K : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Spatial dimension lower bound $5 \le d$. -/
  five_le_dim : 5 ≤ d
  /-- Spatial dimension upper bound $d \le 7$. -/
  dim_le_seven : d ≤ 7
  /-- Source term $f \in L^1(\mathbb{R}^d)$. -/
  integrable_source : Integrable f volume
  /-- Source term $f \in L^2(\mathbb{R}^d)$. -/
  memLp_source : MemLp f 2 volume
  /-- Source term $f$ does not vanish identically on $\mathbb{R}^d$. -/
  source_nontrivial : ¬ (f =ᵐ[volume] 0)
  /-- Integral kernel $\mathcal{K} \in L^1(\mathbb{R}^d)$. -/
  integrable_kernel : Integrable K volume
  /-- Integral kernel $\mathcal{K} \in L^2(\mathbb{R}^d)$. -/
  memLp_kernel : MemLp K 2 volume
  /-- Integral kernel $\mathcal{K}$ does not vanish identically on $\mathbb{R}^d$. -/
  kernel_nontrivial : ¬ (K =ᵐ[volume] 0)

/-- Unique unperturbed solution $u_0 \in H^4(\mathbb{R}^d)$ to the linear
Poisson equation $[-\Delta + \Delta^2] u_0 = f(x)$. -/
def unperturbedSol {d : ℕ} (hd : 5 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) : SobolevH4 d :=
  linearPoissonSol hd hf₁ hf₂

/-- `unperturbedSol` solves $[-\Delta + \Delta^2] u_0 = f(x)$. -/
@[simp]
theorem negLaplacianAddBiharmonicCLM_unperturbedSol {d : ℕ} (hd : 5 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    negLaplacianAddBiharmonicCLM d (unperturbedSol hd hf₁ hf₂) = hf₂.toLp f :=
  negLaplacianAddBiharmonicCLM_linearPoissonSol hd hf₁ hf₂

/-- Nontriviality of the unperturbed solution $u_0$ when $f$ is nontrivial. -/
theorem unperturbedSol_ne_zero {d : ℕ} (hd : 5 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    unperturbedSol hd hf₁ hf₂ ≠ 0 :=
  linearPoissonSol_ne_zero hd hf₁ hf₂ hf_ne

/-- Closed ball $B_\rho := \{u \in H^4(\mathbb{R}^d) \mid \|u\|_{H^4(\mathbb{R}^d)} \le \rho\}$. -/
def sobolevBall (d : ℕ) (ρ : ℝ) : Set (SobolevH4 d) :=
  Metric.closedBall (0 : SobolevH4 d) ρ

/-- Membership characterization for `sobolevBall d ρ`. -/
@[simp]
theorem mem_sobolevBall_iff {d : ℕ} {ρ : ℝ} {u : SobolevH4 d} :
    u ∈ sobolevBall d ρ ↔ ‖u‖ ≤ ρ := by
  simp [sobolevBall, dist_zero_right]

/-- `sobolevBall d ρ` is a complete subset of the Hilbert space `SobolevH4 d`. -/
theorem isComplete_sobolevBall (d : ℕ) (ρ : ℝ) : IsComplete (sobolevBall d ρ) :=
  Metric.isClosed_closedBall.isComplete

/-- `0 ∈ sobolevBall d ρ` whenever `0 ≤ ρ`. -/
theorem zero_mem_sobolevBall {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : SobolevH4 d) ∈ sobolevBall d ρ := by
  simpa using hρ

/-- Radius $c_e \|u_0\|_{H^4(\mathbb{R}^d)} + c_e$ of the target interval $I$. -/
@[expose]
def nonlinearityRadius (d : ℕ) (u₀ : SobolevH4 d) : ℝ :=
  sobolevEmbeddingConst d * ‖u₀‖ + sobolevEmbeddingConst d

/-- Definitional unfolding of `nonlinearityRadius`. -/
theorem nonlinearityRadius_def (d : ℕ) (u₀ : SobolevH4 d) :
    nonlinearityRadius d u₀ = sobolevEmbeddingConst d * ‖u₀‖ + sobolevEmbeddingConst d :=
  rfl

/-- Target interval $I := [-c_e \|u_0\|_{H^4} - c_e, c_e \|u_0\|_{H^4} + c_e]$. -/
@[expose]
def nonlinearityInterval (d : ℕ) (u₀ : SobolevH4 d) : Set ℝ :=
  targetInterval (nonlinearityRadius d u₀)

/-- Definitional unfolding of `nonlinearityInterval`. -/
theorem nonlinearityInterval_eq_Icc (d : ℕ) (u₀ : SobolevH4 d) :
    nonlinearityInterval d u₀ =
      Set.Icc (-(sobolevEmbeddingConst d * ‖u₀‖ + sobolevEmbeddingConst d))
        (sobolevEmbeddingConst d * ‖u₀‖ + sobolevEmbeddingConst d) :=
  rfl

/-- For $d \le 7$, $\rho \le 1$, and $v \in B_\rho$, the sum $u_0(x) + v(x)$ lies in
$I = \text{nonlinearityInterval } d\ u_0$ almost everywhere on $\mathbb{R}^d$. -/
theorem ae_mem_nonlinearityInterval_of_mem_sobolevBall {d : ℕ} (hd : d ≤ 7)
    (u₀ : SobolevH4 d) {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH4 d} (hv : v ∈ sobolevBall d ρ) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      u₀.toLp x + v.toLp x ∈ nonlinearityInterval d u₀ := by
  have hnorm : ‖u₀ + v‖ ≤ ‖u₀‖ + 1 := by
    have hv_le : ‖v‖ ≤ ρ := mem_sobolevBall_iff.mp hv
    have htri : ‖u₀ + v‖ ≤ ‖u₀‖ + ‖v‖ := norm_add_le u₀ v
    linarith
  have hce_pos : 0 < sobolevEmbeddingConst d := sobolevEmbeddingConst_pos hd
  filter_upwards [sobolev_embedding_ae_norm_le hd (u₀ + v),
    Lp.coeFn_add u₀.toLp v.toLp] with x hx hadd
  rw [SobolevH4.toLp_add, hadd, Pi.add_apply] at hx
  have hle : |u₀.toLp x + v.toLp x| ≤ nonlinearityRadius d u₀ := by
    calc |u₀.toLp x + v.toLp x|
        ≤ sobolevEmbeddingConst d * ‖u₀ + v‖ := hx
      _ ≤ sobolevEmbeddingConst d * (‖u₀‖ + 1) :=
          mul_le_mul_of_nonneg_left hnorm hce_pos.le
      _ = nonlinearityRadius d u₀ := by
          dsimp only [nonlinearityRadius]
          ring
  rw [nonlinearityInterval_eq_Icc]
  exact abs_le.mp hle

end SetupDefinitions

/-! ### 2. Stationary, perturbative, and auxiliary
equations -/

section EquationsAndAuxMap

/-- Stationary integro-differential equation:
$[-\Delta + \Delta^2] u(x) = f(x) + \varepsilon \int_{\mathbb{R}^d}
  \mathcal{K}(x - y) g(u(y))\,\mathrm{d}y$. -/
def IsStationarySol {d : ℕ} (f K : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℝ → ℝ) (ε : ℝ) (u : SobolevH4 d) : Prop :=
  ∃ (hf₂ : MemLp f 2 volume) (hconv₂ : MemLp (convRhs K (fun y ↦ g (u.toLp y)) ε) 2 volume),
    negLaplacianAddBiharmonicCLM d u =
      hf₂.toLp f + hconv₂.toLp (convRhs K (fun y ↦ g (u.toLp y)) ε)

/-- Distributional characterization of `IsStationarySol`:
$u \in H^4(\mathbb{R}^d)$ solves `IsStationarySol` if and only if
$-\Delta u + \Delta^2 u = f + \varepsilon (\mathcal{K} * g(u))$ in the sense of tempered
distributions. -/
theorem isStationarySol_iff_distributional {d : ℕ}
    (f K : EuclideanSpace ℝ (Fin d) → ℝ) (g : ℝ → ℝ) (ε : ℝ) (u : SobolevH4 d) :
    IsStationarySol f K g ε u ↔
      ∃ (hf₂ : MemLp f 2 volume)
        (hconv₂ : MemLp (convRhs K (fun y ↦ g (u.toLp y)) ε) 2 volume),
        -Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp)) +
          Δ (Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp))) =
          Lp.toTemperedDistribution
            (Complex.ofRealCLM.compLp
              (hf₂.toLp f + hconv₂.toLp (convRhs K (fun y ↦ g (u.toLp y)) ε))) := by
  simp only [IsStationarySol, negLaplacianAddBiharmonicCLM_eq_iff_distributional]

/-- Perturbative equation:
$[-\Delta + \Delta^2] u_p(x) = \varepsilon \int_{\mathbb{R}^d}
  \mathcal{K}(x - y) g(u_0(y) + u_p(y))\,\mathrm{d}y$. -/
def IsPerturbativeSol {d : ℕ} (u₀ : SobolevH4 d) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℝ → ℝ) (ε : ℝ) (u_p : SobolevH4 d) : Prop :=
  ∃ hconv₂ : MemLp (convRhs K (fun y ↦ g (u₀.toLp y + u_p.toLp y)) ε) 2 volume,
    negLaplacianAddBiharmonicCLM d u_p =
      hconv₂.toLp (convRhs K (fun y ↦ g (u₀.toLp y + u_p.toLp y)) ε)

/-- Auxiliary equation:
$[-\Delta + \Delta^2] u(x) = \varepsilon \int_{\mathbb{R}^d}
  \mathcal{K}(x - y) g(u_0(y) + v(y))\,\mathrm{d}y$. -/
def IsAuxSol {d : ℕ} (u₀ : SobolevH4 d) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℝ → ℝ) (ε : ℝ) (v u : SobolevH4 d) : Prop :=
  ∃ hconv₂ : MemLp (convRhs K (fun y ↦ g (u₀.toLp y + v.toLp y)) ε) 2 volume,
    negLaplacianAddBiharmonicCLM d u =
      hconv₂.toLp (convRhs K (fun y ↦ g (u₀.toLp y + v.toLp y)) ε)

/-- Perturbative decomposition: for $u_0$ solving $[-\Delta + \Delta^2] u_0 = f$,
$u = u_0 + u_p$ solves `(\ref{p})` if and only if $u_p$ solves `(\ref{pert})`. -/
theorem isStationarySol_add_iff_isPerturbativeSol {d : ℕ} (hd : 5 ≤ d)
    {f K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (g : ℝ → ℝ) (ε : ℝ) (u_p : SobolevH4 d) :
    IsStationarySol f K g ε (unperturbedSol hd hf₁ hf₂ + u_p) ↔
      IsPerturbativeSol (unperturbedSol hd hf₁ hf₂) K g ε u_p := by
  let u₀ := unperturbedSol hd hf₁ hf₂
  have hae_comp : (fun y ↦ g ((u₀ + u_p).toLp y)) =ᵐ[volume]
      (fun y ↦ g (u₀.toLp y + u_p.toLp y)) := by
    filter_upwards [Lp.coeFn_add u₀.toLp u_p.toLp] with y hy
    rw [SobolevH4.toLp_add, hy, Pi.add_apply]
  have hae_rhs : convRhs K (fun y ↦ g ((u₀ + u_p).toLp y)) ε =ᵐ[volume]
      convRhs K (fun y ↦ g (u₀.toLp y + u_p.toLp y)) ε :=
    .of_forall (congrFun (convRhs_congr_right K hae_comp ε))
  constructor
  · rintro ⟨hf₂', hconv₂', heq⟩
    have hconv₂ : MemLp (convRhs K (fun y ↦ g (u₀.toLp y + u_p.toLp y)) ε) 2 volume :=
      hconv₂'.ae_eq hae_rhs
    refine ⟨hconv₂, ?_⟩
    rw [map_add, negLaplacianAddBiharmonicCLM_unperturbedSol] at heq
    have hf_eq : hf₂'.toLp f = hf₂.toLp f :=
      Lp.ext_iff.mpr (hf₂'.coeFn_toLp.trans hf₂.coeFn_toLp.symm)
    have hc_eq : hconv₂'.toLp (convRhs K (fun y ↦ g ((u₀ + u_p).toLp y)) ε) =
        hconv₂.toLp (convRhs K (fun y ↦ g (u₀.toLp y + u_p.toLp y)) ε) := by
      apply Lp.ext_iff.mpr
      filter_upwards [hconv₂'.coeFn_toLp, hae_rhs, hconv₂.coeFn_toLp] with x h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
    rw [hf_eq, hc_eq] at heq
    exact add_left_cancel heq
  · rintro ⟨hconv₂, heq⟩
    have hconv₂' : MemLp (convRhs K (fun y ↦ g ((u₀ + u_p).toLp y)) ε) 2 volume :=
      hconv₂.ae_eq hae_rhs.symm
    refine ⟨hf₂, hconv₂', ?_⟩
    rw [map_add, negLaplacianAddBiharmonicCLM_unperturbedSol, heq]
    have hc_eq : hconv₂.toLp (convRhs K (fun y ↦ g (u₀.toLp y + u_p.toLp y)) ε) =
        hconv₂'.toLp (convRhs K (fun y ↦ g ((u₀ + u_p).toLp y)) ε) := by
      apply Lp.ext_iff.mpr
      filter_upwards [hconv₂.coeFn_toLp, hae_rhs, hconv₂'.coeFn_toLp] with x h1 h2 h3
      exact h1.trans (h2.symm.trans h3.symm)
    rw [hc_eq]

/-- Auxiliary fixed-point operator $t_g : H^4(\mathbb{R}^d) \to H^4(\mathbb{R}^d)$ defined by
solving $[-\Delta + \Delta^2] u = \varepsilon (\mathcal{K} * g(u_0 + v))$. -/
def auxMap {d : ℕ} (hd : 5 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume)
    (u₀ : SobolevH4 d) (g : ℝ → ℝ) (ε : ℝ) (v : SobolevH4 d) : SobolevH4 d := by
  classical
  exact if hG₁ : Integrable (fun y ↦ g (u₀.toLp y + v.toLp y)) volume then
    convResolvent hd hK₁ hK₂ hG₁ ε
  else
    0

/-- When $v \in B_\rho$ ($\rho \le 1$) and $g$ is admissible on $I$, the Nemytskii composition
$y \mapsto g(u_0(y) + v(y))$ belongs to $L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ with the
paper's explicit $L^1$ and $L^2$ bounds. -/
theorem nemytskii_bounds_on_sobolevBall {d : ℕ} (hd_upper : d ≤ 7)
    (u₀ : SobolevH4 d) {ρ M : ℝ} (hρ : ρ ≤ 1)
    {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity (nonlinearityInterval d u₀) M g)
    {v : SobolevH4 d} (hv : v ∈ sobolevBall d ρ) :
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u₀.toLp y + v.toLp y
    Integrable (fun y ↦ g (w y)) volume ∧
      MemLp (fun y ↦ g (w y)) 2 volume ∧
      ∫ y, |g (w y)| ≤ (M / 2) * (‖u₀‖ + 1) ^ 2 ∧
      ∫ y, (g (w y)) ^ 2 ≤ (M * (‖u₀‖ + 1)) ^ 2 := by
  dsimp only
  rcases hg with ⟨hM_pos, hg_c2, hg0, hdg0, hM, _⟩
  have hce_pos : 0 < sobolevEmbeddingConst d := sobolevEmbeddingConst_pos hd_upper
  have hR_pos : 0 < nonlinearityRadius d u₀ := by
    rw [nonlinearityRadius_def]
    have hu₀ : 0 ≤ ‖u₀‖ := norm_nonneg u₀
    positivity
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u₀.toLp y + v.toLp y
  have hw_mem : MemLp w 2 volume := (Lp.memLp u₀.toLp).add (Lp.memLp v.toLp)
  have hw_int : ∀ᵐ y, w y ∈ Set.Icc (-(nonlinearityRadius d u₀)) (nonlinearityRadius d u₀) :=
    ae_mem_nonlinearityInterval_of_mem_sobolevBall hd_upper u₀ hρ hv
  obtain ⟨hG₁, hG₁_est⟩ :=
    nemytskii_integrable_and_integral_abs_le hR_pos hg_c2 hg0 hdg0 hM hw_mem hw_int
  obtain ⟨hG₂, hG₂_est⟩ :=
    nemytskii_memLp_two_and_integral_sq_le hR_pos hg_c2 hg0 hM hw_mem hw_int
  have hw_l2_le : Real.sqrt (∫ y, w y ^ 2) ≤ ‖u₀‖ + 1 := by
    have hw_toLp : ‖(u₀ + v).toLp‖ = Real.sqrt (∫ y, w y ^ 2) := by
      have hsq : ‖(u₀ + v).toLp‖ ^ 2 = ∫ y, w y ^ 2 := by
        have hre : ‖(u₀ + v).toLp‖ ^ 2 = ⟪(u₀ + v).toLp, (u₀ + v).toLp⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
        rw [hre, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u₀.toLp v.toLp] with y hy
        rw [SobolevH4.toLp_add, hy, Pi.add_apply, real_inner_self_eq_norm_sq,
          Real.norm_eq_abs, sq_abs]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hv_le : ‖v‖ ≤ ρ := mem_sobolevBall_iff.mp hv
    have htri : ‖u₀ + v‖ ≤ ‖u₀‖ + ‖v‖ := norm_add_le u₀ v
    have htoLp : ‖(u₀ + v).toLp‖ ≤ ‖u₀ + v‖ := (u₀ + v).norm_toLp_le
    linarith
  have hw_sq_le : ∫ y, w y ^ 2 ≤ (‖u₀‖ + 1) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hw_l2_le 2
    rwa [Real.sq_sqrt (integral_nonneg fun y ↦ sq_nonneg (w y))] at h
  have hM_nonneg : 0 ≤ M := hM_pos.le
  refine ⟨hG₁, hG₂, ?_, ?_⟩
  · calc ∫ y, |g (w y)|
        ≤ (M / 2) * ∫ y, w y ^ 2 := hG₁_est
      _ ≤ (M / 2) * (‖u₀‖ + 1) ^ 2 := mul_le_mul_of_nonneg_left hw_sq_le (by positivity)
  · calc ∫ y, (g (w y)) ^ 2
        ≤ M ^ 2 * ∫ y, w y ^ 2 := hG₂_est
      _ ≤ M ^ 2 * (‖u₀‖ + 1) ^ 2 := mul_le_mul_of_nonneg_left hw_sq_le (sq_nonneg M)
      _ = (M * (‖u₀‖ + 1)) ^ 2 := by ring

/-- On $B_\rho$ ($\rho \le 1$), `auxMap` evaluates directly to `convResolvent` and uniquely solves
the auxiliary problem `(\ref{aux})`. -/
theorem auxMap_eq_convResolvent_of_mem_sobolevBall {d : ℕ} (hd : 5 ≤ d) (hd_upper : d ≤ 7)
    {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume)
    (u₀ : SobolevH4 d) {ρ M : ℝ} (hρ : ρ ≤ 1)
    {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity (nonlinearityInterval d u₀) M g)
    (ε : ℝ) {v : SobolevH4 d} (hv : v ∈ sobolevBall d ρ) :
    ∃ hG₁ : Integrable (fun y ↦ g (u₀.toLp y + v.toLp y)) volume,
      auxMap hd hK₁ hK₂ u₀ g ε v = convResolvent hd hK₁ hK₂ hG₁ ε := by
  obtain ⟨hG₁, -, -, -⟩ := nemytskii_bounds_on_sobolevBall hd_upper u₀ hρ hg hv
  refine ⟨hG₁, ?_⟩
  dsimp only [auxMap]
  split_ifs with hcond
  · rfl
  · exact False.elim (hcond hG₁)

/-- For every $v \in B_\rho$, $u = t_g v$ is the unique solution in $H^4(\mathbb{R}^d)$ to
the auxiliary problem `(\ref{aux})`. -/
theorem auxMap_isAuxSol {d : ℕ} (hd : 5 ≤ d) (hd_upper : d ≤ 7)
    {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume)
    (u₀ : SobolevH4 d) {ρ M : ℝ} (hρ : ρ ≤ 1)
    {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity (nonlinearityInterval d u₀) M g)
    (ε : ℝ) {v : SobolevH4 d} (hv : v ∈ sobolevBall d ρ) :
    IsAuxSol u₀ K g ε v (auxMap hd hK₁ hK₂ u₀ g ε v) ∧
      ∀ u, IsAuxSol u₀ K g ε v u → u = auxMap hd hK₁ hK₂ u₀ g ε v := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hG₁, haux⟩ :=
    auxMap_eq_convResolvent_of_mem_sobolevBall hd hd_upper hK₁ hK₂ u₀ hρ hg ε hv
  have hsol : IsAuxSol u₀ K g ε v (auxMap hd hK₁ hK₂ u₀ g ε v) := by
    refine ⟨memLp_convRhs_two hK₁ hK₂ hG₁ ε, ?_⟩
    rw [haux, negLaplacianAddBiharmonicCLM_convResolvent]
  refine ⟨hsol, fun u hu ↦ ?_⟩
  rcases hsol with ⟨hconv₂, heq1⟩
  rcases hu with ⟨hconv₂', heq2⟩
  apply negLaplacianAddBiharmonicCLM_injective d
  rw [heq2, heq1]

/-- Fixed points of $t_g$ inside $B_\rho$ coincide with solutions of the perturbative equation
`(\ref{pert})` inside $B_\rho$. -/
theorem auxMap_fixedPt_iff_isPerturbativeSol {d : ℕ} (hd : 5 ≤ d) (hd_upper : d ≤ 7)
    {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume)
    (u₀ : SobolevH4 d) {ρ M : ℝ} (hρ : ρ ≤ 1)
    {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity (nonlinearityInterval d u₀) M g)
    (ε : ℝ) {u_p : SobolevH4 d} (hu_p : u_p ∈ sobolevBall d ρ) :
    Function.IsFixedPt (auxMap hd hK₁ hK₂ u₀ g ε) u_p ↔
      IsPerturbativeSol u₀ K g ε u_p := by
  obtain ⟨hsol, hunique⟩ := auxMap_isAuxSol hd hd_upper hK₁ hK₂ u₀ hρ hg ε hu_p
  constructor
  · intro hfix
    change auxMap hd hK₁ hK₂ u₀ g ε u_p = u_p at hfix
    have h' : IsAuxSol u₀ K g ε u_p (auxMap hd hK₁ hK₂ u₀ g ε u_p) := hsol
    rwa [hfix] at h'
  · intro hpert
    exact (hunique u_p hpert).symm

end EquationsAndAuxMap

/-! ### 3. Parameter threshold `(\ref{eps})`, self-mapping, and strict contraction -/

section ContractionEstimate

/-- Dimension-dependent bracket coefficient multiplying $M^2 (\|u_0\|_{H^4} + 1)^4$ in
`(\ref{eps})` and `(\ref{uh3e})`:
$\frac{\|\mathcal{K}\|_{L^1}^2 (\|u_0\|_{H^4} + 1)^{\frac{8}{d} - 2} d}{(2\pi)^4 (d - 4)}
  \left(\frac{|S^d|}{16}\right)^{\frac{4}{d}} + \frac{\|\mathcal{K}\|_{L^2}^2}{4}$. -/
@[expose]
def selfMapBracket (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : SobolevH4 d) : ℝ :=
  (∫ x, |K x|) ^ 2 * (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) * (d : ℝ) /
      ((2 * Real.pi) ^ (4 : ℕ) * ((d : ℝ) - 4)) *
    (unitSphereMeasure d / 16) ^ ((4 : ℝ) / (d : ℝ)) +
  (∫ x, K x ^ 2) / 4

/-- Definitional unfolding of `selfMapBracket`. -/
theorem selfMapBracket_def (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : SobolevH4 d) :
    selfMapBracket d K u₀ =
      (∫ x, |K x|) ^ 2 * (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) * (d : ℝ) /
          ((2 * Real.pi) ^ (4 : ℕ) * ((d : ℝ) - 4)) *
        (unitSphereMeasure d / 16) ^ ((4 : ℝ) / (d : ℝ)) +
      (∫ x, K x ^ 2) / 4 :=
  rfl

/-- Explicit upper bound $\varepsilon_{\max}(\rho)$ (`\label{eps}`, `valnbi.tex:391-396`) on the
coupling parameter $\varepsilon$. -/
@[expose]
def epsMax (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : SobolevH4 d)
    (M ρ : ℝ) : ℝ :=
  ρ / (2 * M * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀))

private lemma integral_abs_pos_of_not_ae_zero {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK₁ : Integrable K volume) (hK_ne : ¬ (K =ᵐ[volume] 0)) :
    0 < ∫ x, |K x| := by
  have hnonneg : 0 ≤ ∫ x, |K x| := integral_nonneg fun _ ↦ abs_nonneg _
  refine lt_of_le_of_ne hnonneg (fun heq ↦ hK_ne ?_)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hK₁.abs).mp heq.symm
  filter_upwards [hae] with x hx
  exact abs_eq_zero.mp hx

/-- Positivity of `selfMapBracket` for $d \ge 5$ and nontrivial $\mathcal{K} \in L^1 \cap L^2$. -/
theorem selfMapBracket_pos {d : ℕ} (hd : 5 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume) (hK_ne : ¬ (K =ᵐ[volume] 0))
    (u₀ : SobolevH4 d) :
    0 < selfMapBracket d K u₀ := by
  have hd_real : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hS_pos : 0 < unitSphereMeasure d := unitSphereMeasure_pos (by omega)
  have hK2_pos : 0 < ∫ x, K x ^ 2 := by
    rw [← norm_toLp_sq_eq_integral hK₂]
    have hne : hK₂.toLp K ≠ 0 := by
      intro h0
      apply hK_ne
      filter_upwards [hK₂.coeFn_toLp, Lp.ext_iff.mp h0,
        Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx1 hx2 hx3
      rw [← hx1, hx2, hx3]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hu1_nonneg : 0 ≤ ‖u₀‖ + 1 := by linarith [norm_nonneg u₀]
  have hS16_nonneg : 0 ≤ unitSphereMeasure d / 16 := by positivity
  have hrpow1 : 0 ≤ (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) := Real.rpow_nonneg hu1_nonneg _
  have hrpow2 : 0 ≤ (unitSphereMeasure d / 16) ^ ((4 : ℝ) / (d : ℝ)) :=
    Real.rpow_nonneg hS16_nonneg _
  have hden : 0 < (2 * Real.pi) ^ (4 : ℕ) * ((d : ℝ) - 4) := by
    have hd4 : 0 < (d : ℝ) - 4 := by
      have : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      linarith
    positivity
  have hterm1_nonneg : 0 ≤ (∫ x, |K x|) ^ 2 * (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) * (d : ℝ) /
      ((2 * Real.pi) ^ (4 : ℕ) * ((d : ℝ) - 4)) *
    (unitSphereMeasure d / 16) ^ ((4 : ℝ) / (d : ℝ)) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hrpow1) (Nat.cast_nonneg d))
      hden.le) hrpow2
  dsimp only [selfMapBracket]
  linarith

/-- Positivity of `epsMax` under `Assumption 1.1`, $M > 0$, and $\rho > 0$. -/
theorem epsMax_pos {d : ℕ} (hd : 5 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume) (hK_ne : ¬ (K =ᵐ[volume] 0))
    (u₀ : SobolevH4 d) {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ) :
    0 < epsMax d K u₀ M ρ := by
  have hb := selfMapBracket_pos hd hK₁ hK₂ hK_ne u₀
  have hu1 : 0 < ‖u₀‖ + 1 := by linarith [norm_nonneg u₀]
  dsimp only [epsMax]
  positivity

/-- Algebraic simplification of the spherical radial optimization factor in `selfMapBracket`. -/
theorem rpow_selfMap_algebra {d : ℕ} (hd : 5 ≤ d) {S U : ℝ} (hS : 0 < S) (hU : 0 < U) :
    (S * ((1 / 2 : ℝ) * U) ^ 2 / (4 * (2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4))) ^
        ((4 : ℝ) / (d : ℝ)) *
      ((d : ℝ) / ((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ))) =
    U ^ 2 * (U ^ ((8 : ℝ) / (d : ℝ) - 2) * (d : ℝ) /
        ((2 * Real.pi) ^ (4 : ℕ) * ((d : ℝ) - 4)) *
      (S / 16) ^ ((4 : ℝ) / (d : ℝ))) := by
  have hd_real : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd4_pos : (0 : ℝ) < (d : ℝ) - 4 := by linarith
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hbase_eq :
      S * ((1 / 2 : ℝ) * U) ^ 2 / (4 * (2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4)) =
        (S / 16) * (U ^ 2 * (((2 * Real.pi) ^ (d : ℝ))⁻¹ * ((d : ℝ) - 4)⁻¹)) := by
    field_simp
    ring
  rw [hbase_eq,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (sq_nonneg U) (by positivity),
    Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg hpi_pos.le _)) (inv_nonneg.mpr hd4_pos.le)]
  have hU_pow : (U ^ 2) ^ ((4 : ℝ) / (d : ℝ)) = U ^ ((8 : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_natCast U 2, ← Real.rpow_mul hU.le]
    congr 1
    ring
  have hpi_pow : (((2 * Real.pi) ^ (d : ℝ))⁻¹) ^ ((4 : ℝ) / (d : ℝ)) =
      ((2 * Real.pi) ^ (4 : ℕ))⁻¹ := by
    rw [Real.inv_rpow (Real.rpow_nonneg hpi_pos.le _), ← Real.rpow_mul hpi_pos.le,
      mul_div_cancel₀ _ hd_pos.ne']
    norm_cast
  have hd4_pow : (((d : ℝ) - 4)⁻¹) ^ ((4 : ℝ) / (d : ℝ)) *
      (((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹ = ((d : ℝ) - 4)⁻¹ := by
    rw [Real.inv_rpow hd4_pos.le, ← mul_inv, ← Real.rpow_add hd4_pos]
    have hexp : (4 : ℝ) / (d : ℝ) + ((d : ℝ) - 4) / (d : ℝ) = 1 := by
      field_simp [hd_pos.ne']
      ring
    rw [hexp, Real.rpow_one]
  have hU_split : U ^ ((8 : ℝ) / (d : ℝ)) = U ^ 2 * U ^ ((8 : ℝ) / (d : ℝ) - 2) := by
    rw [← Real.rpow_natCast U 2, ← Real.rpow_add hU]
    congr 1
    ring
  rw [hU_pow, hpi_pow, hU_split, div_eq_mul_inv (d : ℝ)]
  calc (S / 16) ^ ((4 : ℝ) / (d : ℝ)) *
        (U ^ 2 * U ^ ((8 : ℝ) / (d : ℝ) - 2) *
          (((2 * Real.pi) ^ (4 : ℕ))⁻¹ * (((d : ℝ) - 4)⁻¹) ^ ((4 : ℝ) / (d : ℝ)))) *
        ((d : ℝ) * (((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹)
      = U ^ 2 * (U ^ ((8 : ℝ) / (d : ℝ) - 2) * (d : ℝ) *
          ((2 * Real.pi) ^ (4 : ℕ))⁻¹ *
          ((((d : ℝ) - 4)⁻¹) ^ ((4 : ℝ) / (d : ℝ)) *
            (((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹) *
          (S / 16) ^ ((4 : ℝ) / (d : ℝ))) := by ring
    _ = U ^ 2 * (U ^ ((8 : ℝ) / (d : ℝ) - 2) * (d : ℝ) *
          ((2 * Real.pi) ^ (4 : ℕ))⁻¹ * ((d : ℝ) - 4)⁻¹ *
          (S / 16) ^ ((4 : ℝ) / (d : ℝ))) := by rw [hd4_pow]
    _ = _ := by
        rw [div_eq_mul_inv (U ^ ((8 : ℝ) / (d : ℝ) - 2) * (d : ℝ)), mul_inv_rev]
        ring

/-- Quantitative $H^4(\mathbb{R}^d)$ norm bound (`\label{uh3e}`, `valnbi.tex:603-613`) for $t_g v$
when $v \in B_\rho$. -/
theorem norm_auxMap_le_of_mem_sobolevBall {d : ℕ} (hd : 5 ≤ d) (hd_upper : d ≤ 7)
    {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume)
    (u₀ : SobolevH4 d) {ρ M : ℝ} (hρ : ρ ≤ 1)
    {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity (nonlinearityInterval d u₀) M g)
    {ε : ℝ} (hε : 0 ≤ ε) {v : SobolevH4 d} (hv : v ∈ sobolevBall d ρ) :
    ‖auxMap hd hK₁ hK₂ u₀ g ε v‖ ≤
      ε * M * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) := by
  have hM_pos : 0 < M := hg.1
  have hu1_pos : 0 < ‖u₀‖ + 1 := by linarith [norm_nonneg u₀]
  have hS_pos : 0 < unitSphereMeasure d := unitSphereMeasure_pos (by omega)
  obtain ⟨hG₁, hG₂, hGA, hGB⟩ := nemytskii_bounds_on_sobolevBall hd_upper u₀ hρ hg hv
  obtain ⟨hG₁', haux⟩ :=
    auxMap_eq_convResolvent_of_mem_sobolevBall hd hd_upper hK₁ hK₂ u₀ hρ hg ε hv
  have hG₁_eq : hG₁' = hG₁ := Subsingleton.elim _ _
  subst hG₁_eq
  set A : ℝ := (M / 2) * (‖u₀‖ + 1) ^ 2
  set B : ℝ := M * (‖u₀‖ + 1)
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hAB : A / B = (1 / 2 : ℝ) * (‖u₀‖ + 1) := by
    dsimp only [A, B]
    field_simp [hM_pos.ne', hu1_pos.ne']
  have hl2 := norm_convResolvent_toLp_sq_le hd hK₁ hK₂ hG₁' hG₂ hε hA_pos hB_pos hGA hGB
  have hbi := norm_convResolvent_biharmonicL2_sq_le hd hK₁ hK₂ hG₁' ε
  have hGA_sq : (∫ y, |g (u₀.toLp y + v.toLp y)|) ^ 2 ≤ A ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
      abs_of_nonneg hA_pos.le]; exact hGA)
  have hl2_simp : ‖(convResolvent hd hK₁ hK₂ hG₁' ε).toLp‖ ^ 2 ≤
      ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 4 *
        ((∫ x, |K x|) ^ 2 * (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) * (d : ℝ) /
            ((2 * Real.pi) ^ (4 : ℕ) * ((d : ℝ) - 4)) *
          (unitSphereMeasure d / 16) ^ ((4 : ℝ) / (d : ℝ))) := by
    refine hl2.trans_eq ?_
    rw [hAB, mul_assoc (ε ^ 2 * (∫ x, |K x|) ^ 2 * B ^ 2),
      rpow_selfMap_algebra hd hS_pos hu1_pos]
    dsimp only [B]
    ring
  have hbi_simp : ‖(convResolvent hd hK₁ hK₂ hG₁' ε).biharmonicL2‖ ^ 2 ≤
      ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 4 * ((∫ x, K x ^ 2) / 4) := by
    calc ‖(convResolvent hd hK₁ hK₂ hG₁' ε).biharmonicL2‖ ^ 2
        ≤ ε ^ 2 * (∫ y, |g (u₀.toLp y + v.toLp y)|) ^ 2 * ∫ x, K x ^ 2 := hbi
      _ ≤ ε ^ 2 * A ^ 2 * ∫ x, K x ^ 2 := by gcongr
      _ = ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 4 * ((∫ x, K x ^ 2) / 4) := by
          dsimp only [A]
          ring
  have hsq : ‖auxMap hd hK₁ hK₂ u₀ g ε v‖ ^ 2 ≤
      (ε * M * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀)) ^ 2 := by
    rw [haux, SobolevH4.norm_sq_eq]
    have hb_nonneg : 0 ≤ selfMapBracket d K u₀ := by
      dsimp only [selfMapBracket]
      have hu1_nonneg : 0 ≤ ‖u₀‖ + 1 := hu1_pos.le
      have hS16_nonneg : 0 ≤ unitSphereMeasure d / 16 := by positivity
      have hrpow1 : 0 ≤ (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) := Real.rpow_nonneg hu1_nonneg _
      have hrpow2 : 0 ≤ (unitSphereMeasure d / 16) ^ ((4 : ℝ) / (d : ℝ)) :=
        Real.rpow_nonneg hS16_nonneg _
      have hden : 0 < (2 * Real.pi) ^ (4 : ℕ) * ((d : ℝ) - 4) := by
        have hd4 : 0 < (d : ℝ) - 4 := by
          have : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
          linarith
        positivity
      exact add_nonneg
        (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hrpow1) (Nat.cast_nonneg d))
          hden.le) hrpow2)
        (div_nonneg (integral_nonneg fun x ↦ sq_nonneg (K x)) (by norm_num))
    calc ‖(convResolvent hd hK₁ hK₂ hG₁' ε).toLp‖ ^ 2 +
          ‖(convResolvent hd hK₁ hK₂ hG₁' ε).biharmonicL2‖ ^ 2
        ≤ ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 4 *
              ((∫ x, |K x|) ^ 2 * (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) * (d : ℝ) /
                  ((2 * Real.pi) ^ (4 : ℕ) * ((d : ℝ) - 4)) *
                (unitSphereMeasure d / 16) ^ ((4 : ℝ) / (d : ℝ))) +
            ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 4 * ((∫ x, K x ^ 2) / 4) :=
          add_le_add hl2_simp hbi_simp
      _ = ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 4 * selfMapBracket d K u₀ := by
          dsimp only [selfMapBracket]
          ring
      _ = (ε * M * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hb_nonneg]
          ring
  calc ‖auxMap hd hK₁ hK₂ u₀ g ε v‖
      = Real.sqrt (‖auxMap hd hK₁ hK₂ u₀ g ε v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((ε * M * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = ε * M * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) :=
        Real.sqrt_sq (by positivity)

/-- Self-mapping property (`\label{uh3e}`, `valnbi.tex:613-614`): for $0 < \rho \le 1$ and
$0 \le \varepsilon \le \varepsilon_{\max}(\rho)$, $t_g$ maps $B_\rho$ into $B_\rho$. -/
theorem auxMap_mapsTo_sobolevBall {d : ℕ} (hd : 5 ≤ d) (hd_upper : d ≤ 7)
    {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume) (hK_ne : ¬ (K =ᵐ[volume] 0))
    (u₀ : SobolevH4 d) {ρ M : ℝ} (_hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity (nonlinearityInterval d u₀) M g)
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ epsMax d K u₀ M ρ) :
    Set.MapsTo (auxMap hd hK₁ hK₂ u₀ g ε) (sobolevBall d ρ) (sobolevBall d ρ) := by
  intro v hv
  rw [mem_sobolevBall_iff]
  have hM_pos : 0 < M := hg.1
  have hu1_pos : 0 < ‖u₀‖ + 1 := by linarith [norm_nonneg u₀]
  have hb_pos : 0 < selfMapBracket d K u₀ := selfMapBracket_pos hd hK₁ hK₂ hK_ne u₀
  have hden_pos : 0 < 2 * M * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) := by positivity
  have hbound := norm_auxMap_le_of_mem_sobolevBall hd hd_upper hK₁ hK₂ u₀ hρ_le hg hε_nonneg hv
  have hprod : ε * M * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) ≤ ρ / 2 := by
    have h1 : ε * (2 * M * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀)) ≤ ρ := by
      have hmul := mul_le_mul_of_nonneg_right hε_le hden_pos.le
      dsimp only [epsMax] at hmul
      rwa [div_mul_cancel₀ _ hden_pos.ne'] at hmul
    linarith
  linarith

/-- Contraction rate $\sigma$ (`\label{sig}`, `valnbi.tex:817-824`):
$\sigma := M (\|u_0\|_{H^4} + 1) \left\{
  \frac{\|\mathcal{K}\|_{L^1}^2 |S^d|^{\frac{4}{d}} (\|u_0\|_{H^4} + 1)^{\frac{8}{d} - 2}}
    {(2\pi)^4 4^{\frac{4}{d}}} \frac{d}{d - 4} + \|\mathcal{K}\|_{L^2}^2 \right\}^{1/2}$. -/
def contractionSigma (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : SobolevH4 d)
    (M : ℝ) : ℝ :=
  M * (‖u₀‖ + 1) *
    Real.sqrt
      ((∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
          (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
          ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
          ((d : ℝ) / ((d : ℝ) - 4)) +
        ∫ x, K x ^ 2)

/-- Nonnegativity of `contractionSigma` for $d \ge 5$ and $M \ge 0$. -/
theorem contractionSigma_nonneg {d : ℕ} (u₀ : SobolevH4 d) {M : ℝ} (hM : 0 ≤ M)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ contractionSigma d K u₀ M := by
  have hu1 : 0 ≤ ‖u₀‖ + 1 := by linarith [norm_nonneg u₀]
  dsimp only [contractionSigma]
  positivity

private lemma rpow_contraction_algebra {d : ℕ} (hd : 5 ≤ d) {S U : ℝ} (hS : 0 < S) (hU : 0 < U) :
    (S * U ^ 2 / (4 * (2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4))) ^ ((4 : ℝ) / (d : ℝ)) *
      ((d : ℝ) / ((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ))) =
    U ^ 2 * (S ^ ((4 : ℝ) / (d : ℝ)) * U ^ ((8 : ℝ) / (d : ℝ) - 2) /
        ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
      ((d : ℝ) / ((d : ℝ) - 4))) := by
  have hd_real : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd4_pos : (0 : ℝ) < (d : ℝ) - 4 := by linarith
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hbase_eq :
      S * U ^ 2 / (4 * (2 * Real.pi) ^ (d : ℝ) * ((d : ℝ) - 4)) =
        S * (U ^ 2 * ((4 : ℝ)⁻¹ * (((2 * Real.pi) ^ (d : ℝ))⁻¹ * ((d : ℝ) - 4)⁻¹))) := by
    field_simp
  rw [hbase_eq,
    Real.mul_rpow hS.le (by positivity),
    Real.mul_rpow (sq_nonneg U) (by positivity),
    Real.mul_rpow (by norm_num) (by positivity),
    Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg hpi_pos.le _)) (inv_nonneg.mpr hd4_pos.le)]
  have hU_pow : (U ^ 2) ^ ((4 : ℝ) / (d : ℝ)) = U ^ ((8 : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_natCast U 2, ← Real.rpow_mul hU.le]
    congr 1
    ring
  have h4_pow : ((4 : ℝ)⁻¹) ^ ((4 : ℝ) / (d : ℝ)) = ((4 : ℝ) ^ ((4 : ℝ) / (d : ℝ)))⁻¹ :=
    Real.inv_rpow (by norm_num) _
  have hpi_pow : (((2 * Real.pi) ^ (d : ℝ))⁻¹) ^ ((4 : ℝ) / (d : ℝ)) =
      ((2 * Real.pi) ^ (4 : ℕ))⁻¹ := by
    rw [Real.inv_rpow (Real.rpow_nonneg hpi_pos.le _), ← Real.rpow_mul hpi_pos.le,
      mul_div_cancel₀ _ hd_pos.ne']
    norm_cast
  have hd4_pow : (((d : ℝ) - 4)⁻¹) ^ ((4 : ℝ) / (d : ℝ)) *
      (((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹ = ((d : ℝ) - 4)⁻¹ := by
    rw [Real.inv_rpow hd4_pos.le, ← mul_inv, ← Real.rpow_add hd4_pos]
    have hexp : (4 : ℝ) / (d : ℝ) + ((d : ℝ) - 4) / (d : ℝ) = 1 := by
      field_simp [hd_pos.ne']
      ring
    rw [hexp, Real.rpow_one]
  have hU_split : U ^ ((8 : ℝ) / (d : ℝ)) = U ^ 2 * U ^ ((8 : ℝ) / (d : ℝ) - 2) := by
    rw [← Real.rpow_natCast U 2, ← Real.rpow_add hU]
    congr 1
    ring
  rw [hU_pow, h4_pow, hpi_pow, hU_split, div_eq_mul_inv (d : ℝ)]
  calc S ^ ((4 : ℝ) / (d : ℝ)) *
        (U ^ 2 * U ^ ((8 : ℝ) / (d : ℝ) - 2) *
          (((4 : ℝ) ^ ((4 : ℝ) / (d : ℝ)))⁻¹ *
            (((2 * Real.pi) ^ (4 : ℕ))⁻¹ * (((d : ℝ) - 4)⁻¹) ^ ((4 : ℝ) / (d : ℝ))))) *
        ((d : ℝ) * (((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹)
      = U ^ 2 * (S ^ ((4 : ℝ) / (d : ℝ)) * U ^ ((8 : ℝ) / (d : ℝ) - 2) *
          ((2 * Real.pi) ^ (4 : ℕ))⁻¹ * ((4 : ℝ) ^ ((4 : ℝ) / (d : ℝ)))⁻¹ *
          ((d : ℝ) * ((((d : ℝ) - 4)⁻¹) ^ ((4 : ℝ) / (d : ℝ)) *
            (((d : ℝ) - 4) ^ (((d : ℝ) - 4) / (d : ℝ)))⁻¹))) := by ring
    _ = U ^ 2 * (S ^ ((4 : ℝ) / (d : ℝ)) * U ^ ((8 : ℝ) / (d : ℝ) - 2) *
          ((2 * Real.pi) ^ (4 : ℕ))⁻¹ * ((4 : ℝ) ^ ((4 : ℝ) / (d : ℝ)))⁻¹ *
          ((d : ℝ) * ((d : ℝ) - 4)⁻¹)) := by rw [hd4_pow]
    _ = _ := by
        field_simp

/-- Lipschitz contraction estimate (`\label{contr}`, `valnbi.tex:753-763`) for $t_g$ on $B_\rho$:
$\|t_g v_1 - t_g v_2\|_{H^4(\mathbb{R}^d)} \le (\varepsilon \sigma)
  \|v_1 - v_2\|_{H^4(\mathbb{R}^d)}$. -/
theorem norm_auxMap_sub_le_of_mem_sobolevBall {d : ℕ} (hd : 5 ≤ d) (hd_upper : d ≤ 7)
    {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume)
    (u₀ : SobolevH4 d) {ρ M : ℝ} (hρ : ρ ≤ 1)
    {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity (nonlinearityInterval d u₀) M g)
    {ε : ℝ} (hε : 0 ≤ ε)
    {v₁ v₂ : SobolevH4 d} (hv₁ : v₁ ∈ sobolevBall d ρ) (hv₂ : v₂ ∈ sobolevBall d ρ) :
    ‖auxMap hd hK₁ hK₂ u₀ g ε v₁ - auxMap hd hK₁ hK₂ u₀ g ε v₂‖ ≤
      ε * contractionSigma d K u₀ M * ‖v₁ - v₂‖ := by
  by_cases hv_eq : v₁ = v₂
  · subst hv_eq
    simp
  have hv_pos : 0 < ‖v₁ - v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv_eq)
  have hM_pos : 0 < M := hg.1
  have hu1_pos : 0 < ‖u₀‖ + 1 := by linarith [norm_nonneg u₀]
  have hS_pos : 0 < unitSphereMeasure d := unitSphereMeasure_pos (by omega)
  have hce_pos : 0 < sobolevEmbeddingConst d := sobolevEmbeddingConst_pos hd_upper
  have hR_pos : 0 < nonlinearityRadius d u₀ := by
    rw [nonlinearityRadius_def]
    have hu₀ : 0 ≤ ‖u₀‖ := norm_nonneg u₀
    positivity
  rcases hg with ⟨_, hg_c2, hg0, hdg0, hM, hz_ne⟩
  let w₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u₀.toLp y + v₁.toLp y
  let w₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u₀.toLp y + v₂.toLp y
  let dG : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ g (w₁ y) - g (w₂ y)
  have hw₁_mem : MemLp w₁ 2 volume := (Lp.memLp u₀.toLp).add (Lp.memLp v₁.toLp)
  have hw₂_mem : MemLp w₂ 2 volume := (Lp.memLp u₀.toLp).add (Lp.memLp v₂.toLp)
  have hw₁_int : ∀ᵐ y, w₁ y ∈ Set.Icc (-(nonlinearityRadius d u₀)) (nonlinearityRadius d u₀) :=
    ae_mem_nonlinearityInterval_of_mem_sobolevBall hd_upper u₀ hρ hv₁
  have hw₂_int : ∀ᵐ y, w₂ y ∈ Set.Icc (-(nonlinearityRadius d u₀)) (nonlinearityRadius d u₀) :=
    ae_mem_nonlinearityInterval_of_mem_sobolevBall hd_upper u₀ hρ hv₂
  have hadm : IsAdmissibleNonlinearity (nonlinearityInterval d u₀) M g :=
    ⟨hM_pos, hg_c2, hg0, hdg0, hM, hz_ne⟩
  obtain ⟨hG₁_1, -, -, -⟩ := nemytskii_bounds_on_sobolevBall hd_upper u₀ hρ hadm hv₁
  obtain ⟨hG₂_1, -, -, -⟩ := nemytskii_bounds_on_sobolevBall hd_upper u₀ hρ hadm hv₂
  obtain ⟨hdG₁, hdG₁_est⟩ :=
    nemytskii_sub_integrable_and_integral_abs_le hR_pos hg_c2 hdg0 hM hw₁_mem hw₂_mem hw₁_int
      hw₂_int
  obtain ⟨hdG₂, hdG₂_est⟩ :=
    nemytskii_sub_memLp_two_and_integral_sq_le hR_pos hg_c2 hM hw₁_mem hw₂_mem hw₁_int hw₂_int
  have hw_diff_l2 : Real.sqrt (∫ y, (w₁ y - w₂ y) ^ 2) ≤ ‖v₁ - v₂‖ := by
    have hsq : ‖(v₁ - v₂).toLp‖ ^ 2 = ∫ y, (w₁ y - w₂ y) ^ 2 := by
      have hre : ‖(v₁ - v₂).toLp‖ ^ 2 = ⟪(v₁ - v₂).toLp, (v₁ - v₂).toLp⟫_ℝ :=
        (real_inner_self_eq_norm_sq _).symm
      rw [hre, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub v₁.toLp v₂.toLp] with y hy
      rw [SobolevH4.toLp_sub, hy, Pi.sub_apply, real_inner_self_eq_norm_sq,
        Real.norm_eq_abs, sq_abs]
      have hsub_eq : w₁ y - w₂ y = v₁.toLp y - v₂.toLp y := by
        dsimp only [w₁, w₂]
        ring
      rw [hsub_eq]
    calc Real.sqrt (∫ y, (w₁ y - w₂ y) ^ 2)
        = ‖(v₁ - v₂).toLp‖ := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ ‖v₁ - v₂‖ := (v₁ - v₂).norm_toLp_le
  have hw₁_l2 : Real.sqrt (∫ y, w₁ y ^ 2) ≤ ‖u₀‖ + 1 := by
    have hsq : ‖(u₀ + v₁).toLp‖ ^ 2 = ∫ y, w₁ y ^ 2 := by
      have hre : ‖(u₀ + v₁).toLp‖ ^ 2 = ⟪(u₀ + v₁).toLp, (u₀ + v₁).toLp⟫_ℝ :=
        (real_inner_self_eq_norm_sq _).symm
      rw [hre, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add u₀.toLp v₁.toLp] with y hy
      rw [SobolevH4.toLp_add, hy, Pi.add_apply, real_inner_self_eq_norm_sq,
        Real.norm_eq_abs, sq_abs]
    have hnorm_eq : Real.sqrt (∫ y, w₁ y ^ 2) = ‖(u₀ + v₁).toLp‖ := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hv_le : ‖v₁‖ ≤ ρ := mem_sobolevBall_iff.mp hv₁
    have htri : ‖u₀ + v₁‖ ≤ ‖u₀‖ + ‖v₁‖ := norm_add_le u₀ v₁
    have htoLp : ‖(u₀ + v₁).toLp‖ ≤ ‖u₀ + v₁‖ := (u₀ + v₁).norm_toLp_le
    linarith
  have hw₂_l2 : Real.sqrt (∫ y, w₂ y ^ 2) ≤ ‖u₀‖ + 1 := by
    have hsq : ‖(u₀ + v₂).toLp‖ ^ 2 = ∫ y, w₂ y ^ 2 := by
      have hre : ‖(u₀ + v₂).toLp‖ ^ 2 = ⟪(u₀ + v₂).toLp, (u₀ + v₂).toLp⟫_ℝ :=
        (real_inner_self_eq_norm_sq _).symm
      rw [hre, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add u₀.toLp v₂.toLp] with y hy
      rw [SobolevH4.toLp_add, hy, Pi.add_apply, real_inner_self_eq_norm_sq,
        Real.norm_eq_abs, sq_abs]
    have hnorm_eq : Real.sqrt (∫ y, w₂ y ^ 2) = ‖(u₀ + v₂).toLp‖ := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hv_le : ‖v₂‖ ≤ ρ := mem_sobolevBall_iff.mp hv₂
    have htri : ‖u₀ + v₂‖ ≤ ‖u₀‖ + ‖v₂‖ := norm_add_le u₀ v₂
    have htoLp : ‖(u₀ + v₂).toLp‖ ≤ ‖u₀ + v₂‖ := (u₀ + v₂).norm_toLp_le
    linarith
  set A : ℝ := M * ‖v₁ - v₂‖ * (‖u₀‖ + 1)
  set B : ℝ := M * ‖v₁ - v₂‖
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hdG_A : ∫ y, |dG y| ≤ A := by
    calc ∫ y, |dG y|
        ≤ (M / 2) * Real.sqrt (∫ y, (w₁ y - w₂ y) ^ 2) *
            (Real.sqrt (∫ y, w₁ y ^ 2) + Real.sqrt (∫ y, w₂ y ^ 2)) := hdG₁_est
      _ ≤ (M / 2) * ‖v₁ - v₂‖ * ((‖u₀‖ + 1) + (‖u₀‖ + 1)) := by
          gcongr
      _ = A := by
          dsimp only [A]
          ring
  have hdG_B : ∫ y, dG y ^ 2 ≤ B ^ 2 := by
    have hsq : ∫ y, (w₁ y - w₂ y) ^ 2 ≤ ‖v₁ - v₂‖ ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hw_diff_l2 2
      rwa [Real.sq_sqrt (integral_nonneg fun y ↦ sq_nonneg (w₁ y - w₂ y))] at h
    calc ∫ y, dG y ^ 2
        ≤ M ^ 2 * ∫ y, (w₁ y - w₂ y) ^ 2 := hdG₂_est
      _ ≤ M ^ 2 * ‖v₁ - v₂‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg M)
      _ = B ^ 2 := by
          dsimp only [B]
          ring
  have hdiff_eq : auxMap hd hK₁ hK₂ u₀ g ε v₁ - auxMap hd hK₁ hK₂ u₀ g ε v₂ =
      convResolvent hd hK₁ hK₂ hdG₁ ε := by
    have h1 : auxMap hd hK₁ hK₂ u₀ g ε v₁ = convResolvent hd hK₁ hK₂ hG₁_1 ε := by
      dsimp only [auxMap]
      split_ifs with hcond
      · rfl
      · exact False.elim (hcond hG₁_1)
    have h2 : auxMap hd hK₁ hK₂ u₀ g ε v₂ = convResolvent hd hK₁ hK₂ hG₂_1 ε := by
      dsimp only [auxMap]
      split_ifs with hcond
      · rfl
      · exact False.elim (hcond hG₂_1)
    rw [h1, h2]
    refine convResolvent_unique hd hK₁ hK₂ hdG₁ ε ?_
    rw [map_sub, negLaplacianAddBiharmonicCLM_convResolvent,
      negLaplacianAddBiharmonicCLM_convResolvent]
    apply Lp.ext_iff.mpr
    have hae_conv : convRhs K (fun y ↦ g (w₁ y)) ε - convRhs K (fun y ↦ g (w₂ y)) ε =ᵐ[volume]
        convRhs K dG ε := by
      filter_upwards [convRhs_sub_right hK₁ hG₁_1 hG₂_1 ε] with x hx
      rw [Pi.sub_apply]
      exact hx.symm
    filter_upwards [Lp.coeFn_sub
        ((memLp_convRhs_two hK₁ hK₂ hG₁_1 ε).toLp (convRhs K (fun y ↦ g (w₁ y)) ε))
        ((memLp_convRhs_two hK₁ hK₂ hG₂_1 ε).toLp (convRhs K (fun y ↦ g (w₂ y)) ε)),
      (memLp_convRhs_two hK₁ hK₂ hG₁_1 ε).coeFn_toLp,
      (memLp_convRhs_two hK₁ hK₂ hG₂_1 ε).coeFn_toLp,
      hae_conv, (memLp_convRhs_two hK₁ hK₂ hdG₁ ε).coeFn_toLp] with x h1' h2' h3' h4' h5'
    rw [h1', Pi.sub_apply, h2', h3', h5']
    exact h4'
  have hAB : A / B = ‖u₀‖ + 1 := by
    dsimp only [A, B]
    field_simp [hM_pos.ne', hv_pos.ne']
  have hl2 := norm_convResolvent_toLp_sq_le hd hK₁ hK₂ hdG₁ hdG₂ hε hA_pos hB_pos hdG_A hdG_B
  have hbi := norm_convResolvent_biharmonicL2_sq_le hd hK₁ hK₂ hdG₁ ε
  have hdG_A_sq : (∫ y, |dG y|) ^ 2 ≤ A ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
      abs_of_nonneg hA_pos.le]; exact hdG_A)
  have hl2_simp : ‖(convResolvent hd hK₁ hK₂ hdG₁ ε).toLp‖ ^ 2 ≤
      ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 2 * ‖v₁ - v₂‖ ^ 2 *
        ((∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
            (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
            ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
          ((d : ℝ) / ((d : ℝ) - 4))) := by
    refine hl2.trans_eq ?_
    rw [hAB, mul_assoc (ε ^ 2 * (∫ x, |K x|) ^ 2 * B ^ 2),
      rpow_contraction_algebra hd hS_pos hu1_pos]
    dsimp only [B]
    ring
  have hbi_simp : ‖(convResolvent hd hK₁ hK₂ hdG₁ ε).biharmonicL2‖ ^ 2 ≤
      ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 2 * ‖v₁ - v₂‖ ^ 2 * ∫ x, K x ^ 2 := by
    calc ‖(convResolvent hd hK₁ hK₂ hdG₁ ε).biharmonicL2‖ ^ 2
        ≤ ε ^ 2 * (∫ y, |dG y|) ^ 2 * ∫ x, K x ^ 2 := hbi
      _ ≤ ε ^ 2 * A ^ 2 * ∫ x, K x ^ 2 := by gcongr
      _ = ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 2 * ‖v₁ - v₂‖ ^ 2 * ∫ x, K x ^ 2 := by
          dsimp only [A]
          ring
  have hsq : ‖auxMap hd hK₁ hK₂ u₀ g ε v₁ - auxMap hd hK₁ hK₂ u₀ g ε v₂‖ ^ 2 ≤
      (ε * contractionSigma d K u₀ M * ‖v₁ - v₂‖) ^ 2 := by
    rw [hdiff_eq, SobolevH4.norm_sq_eq]
    have hd_real : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd4_pos : (0 : ℝ) < (d : ℝ) - 4 := by linarith
    have hrad_nonneg : 0 ≤
        (∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
            (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
            ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
            ((d : ℝ) / ((d : ℝ) - 4)) +
          ∫ x, K x ^ 2 := by
      have ht1_nonneg : 0 ≤
          (∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
              (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
              ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
              ((d : ℝ) / ((d : ℝ) - 4)) :=
        mul_nonneg
          (div_nonneg
            (mul_nonneg
              (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hS_pos.le _))
              (Real.rpow_nonneg hu1_pos.le _))
            (mul_nonneg (pow_nonneg (by positivity) _) (Real.rpow_nonneg (by norm_num) _)))
          (div_nonneg hd_pos.le hd4_pos.le)
      have ht2_nonneg : 0 ≤ ∫ x, K x ^ 2 := integral_nonneg fun x ↦ sq_nonneg (K x)
      linarith
    calc ‖(convResolvent hd hK₁ hK₂ hdG₁ ε).toLp‖ ^ 2 +
          ‖(convResolvent hd hK₁ hK₂ hdG₁ ε).biharmonicL2‖ ^ 2
        ≤ ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 2 * ‖v₁ - v₂‖ ^ 2 *
              ((∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
                  (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
                  ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
                ((d : ℝ) / ((d : ℝ) - 4))) +
            ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 2 * ‖v₁ - v₂‖ ^ 2 * ∫ x, K x ^ 2 :=
          add_le_add hl2_simp hbi_simp
      _ = (ε * contractionSigma d K u₀ M * ‖v₁ - v₂‖) ^ 2 := by
          dsimp only [contractionSigma]
          have hsq_rad :
              (Real.sqrt
                ((∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
                    (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
                    ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
                  ((d : ℝ) / ((d : ℝ) - 4)) +
                ∫ x, K x ^ 2)) ^ 2 =
              (∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
                  (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
                  ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
                ((d : ℝ) / ((d : ℝ) - 4)) +
              ∫ x, K x ^ 2 :=
            Real.sq_sqrt hrad_nonneg
          calc ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 2 * ‖v₁ - v₂‖ ^ 2 *
                ((∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
                    (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
                    ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
                  ((d : ℝ) / ((d : ℝ) - 4))) +
              ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 2 * ‖v₁ - v₂‖ ^ 2 * ∫ x, K x ^ 2
            = ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 2 * ‖v₁ - v₂‖ ^ 2 *
                ((∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
                    (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
                    ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
                  ((d : ℝ) / ((d : ℝ) - 4)) +
                ∫ x, K x ^ 2) := by ring
          _ = ε ^ 2 * M ^ 2 * (‖u₀‖ + 1) ^ 2 * ‖v₁ - v₂‖ ^ 2 *
                (Real.sqrt
                  ((∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
                      (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
                      ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
                    ((d : ℝ) / ((d : ℝ) - 4)) +
                  ∫ x, K x ^ 2)) ^ 2 := by
              conv_lhs => rw [← hsq_rad]
          _ = _ := by ring
  have hsig_nonneg := contractionSigma_nonneg u₀ hM_pos.le K
  calc ‖auxMap hd hK₁ hK₂ u₀ g ε v₁ - auxMap hd hK₁ hK₂ u₀ g ε v₂‖
      = Real.sqrt (‖auxMap hd hK₁ hK₂ u₀ g ε v₁ - auxMap hd hK₁ hK₂ u₀ g ε v₂‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((ε * contractionSigma d K u₀ M * ‖v₁ - v₂‖) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = ε * contractionSigma d K u₀ M * ‖v₁ - v₂‖ :=
        Real.sqrt_sq (by positivity)

/-- Strict contraction inequality $\varepsilon \sigma < 1$ (`\label{sigma}`, `valnbi.tex:764-765`,
`813`) for all $0 \le \varepsilon \le \varepsilon_{\max}(\rho)$ when $0 < \rho \le 1$. -/
theorem eps_mul_contractionSigma_lt_one {d : ℕ} (hd : 5 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume) (hK_ne : ¬ (K =ᵐ[volume] 0))
    (u₀ : SobolevH4 d) {M ρ : ℝ} (hM : 0 < M) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {ε : ℝ} (_hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ epsMax d K u₀ M ρ) :
    ε * contractionSigma d K u₀ M < 1 := by
  have hd_real : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd4_pos : (0 : ℝ) < (d : ℝ) - 4 := by linarith
  have hS_pos : 0 < unitSphereMeasure d := unitSphereMeasure_pos (by omega)
  have hu1_pos : 0 < ‖u₀‖ + 1 := by linarith [norm_nonneg u₀]
  have hu1_nonneg : 0 ≤ ‖u₀‖ + 1 := hu1_pos.le
  have hS16_nonneg : 0 ≤ unitSphereMeasure d / 16 := by positivity
  have hb_pos : 0 < selfMapBracket d K u₀ := selfMapBracket_pos hd hK₁ hK₂ hK_ne u₀
  have hK1_pos : 0 < ∫ x, |K x| := integral_abs_pos_of_not_ae_zero hK₁ hK_ne
  have hden_pos : 0 < 2 * M * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) := by positivity
  have h16_split : (unitSphereMeasure d / 16) ^ ((4 : ℝ) / (d : ℝ)) =
      unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) /
        ((4 : ℝ) ^ ((4 : ℝ) / (d : ℝ)) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) := by
    rw [Real.div_rpow hS_pos.le (by norm_num),
      show (16 : ℝ) = 4 * 4 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have h4_lt : (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ)) < 4 := by
    have hexp : (4 : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by linarith)
    calc (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))
        < (4 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
      _ = 4 := Real.rpow_one 4
  have hrad_lt :
      (∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
          (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
          ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
          ((d : ℝ) / ((d : ℝ) - 4)) +
        ∫ x, K x ^ 2 <
      4 * selfMapBracket d K u₀ := by
    have ht1_lt :
        (∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
            (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
            ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
            ((d : ℝ) / ((d : ℝ) - 4)) <
          4 * ((∫ x, |K x|) ^ 2 * (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) * (d : ℝ) /
              ((2 * Real.pi) ^ (4 : ℕ) * ((d : ℝ) - 4)) *
            (unitSphereMeasure d / 16) ^ ((4 : ℝ) / (d : ℝ))) := by
      have hrew :
          (∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
              (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
              ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
              ((d : ℝ) / ((d : ℝ) - 4)) =
            (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ)) *
              ((∫ x, |K x|) ^ 2 * (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) * (d : ℝ) /
                  ((2 * Real.pi) ^ (4 : ℕ) * ((d : ℝ) - 4)) *
                (unitSphereMeasure d / 16) ^ ((4 : ℝ) / (d : ℝ))) := by
        rw [h16_split]
        field_simp
      rw [hrew]
      exact mul_lt_mul_of_pos_right h4_lt (by positivity)
    dsimp only [selfMapBracket]
    linarith
  have hsqrt_lt :
      Real.sqrt
          ((∫ x, |K x|) ^ 2 * unitSphereMeasure d ^ ((4 : ℝ) / (d : ℝ)) *
              (‖u₀‖ + 1) ^ ((8 : ℝ) / (d : ℝ) - 2) /
              ((2 * Real.pi) ^ (4 : ℕ) * (4 : ℝ) ^ ((4 : ℝ) / (d : ℝ))) *
              ((d : ℝ) / ((d : ℝ) - 4)) +
            ∫ x, K x ^ 2) <
        2 * Real.sqrt (selfMapBracket d K u₀) := by
    calc Real.sqrt _
        < Real.sqrt (4 * selfMapBracket d K u₀) := Real.sqrt_lt_sqrt (by positivity) hrad_lt
      _ = Real.sqrt (2 ^ 2 * selfMapBracket d K u₀) := by norm_num
      _ = 2 * Real.sqrt (selfMapBracket d K u₀) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsig_lt : contractionSigma d K u₀ M <
      2 * M * (‖u₀‖ + 1) * Real.sqrt (selfMapBracket d K u₀) := by
    dsimp only [contractionSigma]
    calc M * (‖u₀‖ + 1) * Real.sqrt _
        < M * (‖u₀‖ + 1) * (2 * Real.sqrt (selfMapBracket d K u₀)) :=
          mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
      _ = 2 * M * (‖u₀‖ + 1) * Real.sqrt (selfMapBracket d K u₀) := by ring
  have hrho_le_u1 : ρ ≤ ‖u₀‖ + 1 := by linarith [norm_nonneg u₀]
  have hprod_le :
      (2 * M * (‖u₀‖ + 1) * Real.sqrt (selfMapBracket d K u₀)) * ρ ≤
        2 * M * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) := by
    calc (2 * M * (‖u₀‖ + 1) * Real.sqrt (selfMapBracket d K u₀)) * ρ
        ≤ (2 * M * (‖u₀‖ + 1) * Real.sqrt (selfMapBracket d K u₀)) * (‖u₀‖ + 1) :=
          mul_le_mul_of_nonneg_left hrho_le_u1 (by positivity)
      _ = 2 * M * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀) := by ring
  have heps_pos := epsMax_pos hd hK₁ hK₂ hK_ne u₀ hM hρ_pos
  have heps_sig : ε * contractionSigma d K u₀ M <
      epsMax d K u₀ M ρ * (2 * M * (‖u₀‖ + 1) * Real.sqrt (selfMapBracket d K u₀)) := by
    calc ε * contractionSigma d K u₀ M
        ≤ epsMax d K u₀ M ρ * contractionSigma d K u₀ M :=
          mul_le_mul_of_nonneg_right hε_le (contractionSigma_nonneg u₀ hM.le K)
      _ < epsMax d K u₀ M ρ * (2 * M * (‖u₀‖ + 1) * Real.sqrt (selfMapBracket d K u₀)) :=
          mul_lt_mul_of_pos_left hsig_lt heps_pos
  have heps_le_one :
      epsMax d K u₀ M ρ * (2 * M * (‖u₀‖ + 1) * Real.sqrt (selfMapBracket d K u₀)) ≤ 1 := by
    dsimp only [epsMax]
    rw [div_mul_eq_mul_div, div_le_one hden_pos, mul_comm ρ]
    exact hprod_le
  exact heps_sig.trans_le heps_le_one

/-- Restriction of $t_g$ to $B_\rho$ is a strict contraction (`ContractingWith`) for all
$0 \le \varepsilon \le \varepsilon_{\max}(\rho)$ when $0 < \rho \le 1$. -/
theorem auxMap_contractingWith_on_sobolevBall {d : ℕ} (hd : 5 ≤ d) (hd_upper : d ≤ 7)
    {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁ : Integrable K volume) (hK₂ : MemLp K 2 volume) (hK_ne : ¬ (K =ᵐ[volume] 0))
    (u₀ : SobolevH4 d) {ρ M : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity (nonlinearityInterval d u₀) M g)
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ epsMax d K u₀ M ρ) :
    let hmaps := auxMap_mapsTo_sobolevBall hd hd_upper hK₁ hK₂ hK_ne u₀
      hρ_pos hρ_le hg hε_nonneg hε_le
    ContractingWith
      ⟨ε * contractionSigma d K u₀ M, mul_nonneg hε_nonneg (contractionSigma_nonneg u₀ hg.1.le K)⟩
      (hmaps.restrict (auxMap hd hK₁ hK₂ u₀ g ε) (sobolevBall d ρ) (sobolevBall d ρ)) := by
  dsimp only
  refine ⟨eps_mul_contractionSigma_lt_one hd hK₁ hK₂ hK_ne u₀ hg.1 hρ_pos hρ_le hε_nonneg hε_le,
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  exact norm_auxMap_sub_le_of_mem_sobolevBall hd hd_upper hK₁ hK₂ u₀ hρ_le hg hε_nonneg x.2 y.2

end ContractionEstimate

/-! ### 4. `Theorem 1.3`, resulting solutions, and $\varepsilon \to 0^+$ asymptotics -/

section TheoremOneThree

/-- `Theorem 1.3` (`valnbi.tex:383-399`): under `Assumption 1.1` and
`Assumption 1.2`, for every $\rho \in (0, 1]$ and $0 < \varepsilon \le \varepsilon_{\max}(\rho)$,
equation `(\ref{aux})` defines a strict contraction $t_g : B_\rho \to B_\rho$ whose unique fixed
point $u_p \in B_\rho$ is the unique solution of the perturbative equation `(\ref{pert})` in
$B_\rho$. -/
theorem theorem_1_3_existence_unique_perturbedSol {d : ℕ}
    {f K : EuclideanSpace ℝ (Fin d) → ℝ}
    (h11 : IsAdmissibleSourceAndKernel d f K)
    {ρ M : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g)
    {ε : ℝ} (_hε_pos : 0 < ε)
    (hε_le : ε ≤ epsMax d K
      (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) M ρ) :
    let u₀ := unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source
    let tg := auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g ε
    Set.MapsTo tg (sobolevBall d ρ) (sobolevBall d ρ) ∧
      (∃ L : ℝ≥0, L < 1 ∧ ∀ v₁ ∈ sobolevBall d ρ, ∀ v₂ ∈ sobolevBall d ρ,
        ‖tg v₁ - tg v₂‖ ≤ (L : ℝ) * ‖v₁ - v₂‖) ∧
      ∃! u_p : SobolevH4 d, u_p ∈ sobolevBall d ρ ∧ IsPerturbativeSol u₀ K g ε u_p := by
  dsimp only
  let u₀ := unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source
  let tg := auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel u₀ g ε
  have hε_nonneg : 0 ≤ ε := _hε_pos.le
  have hmaps := auxMap_mapsTo_sobolevBall h11.five_le_dim h11.dim_le_seven
    h11.integrable_kernel h11.memLp_kernel h11.kernel_nontrivial u₀
    hρ_pos hρ_le hg hε_nonneg hε_le
  have hcontr := auxMap_contractingWith_on_sobolevBall h11.five_le_dim h11.dim_le_seven
    h11.integrable_kernel h11.memLp_kernel h11.kernel_nontrivial u₀
    hρ_pos hρ_le hg hε_nonneg hε_le
  dsimp only at hcontr
  refine ⟨hmaps,
    ⟨⟨ε * contractionSigma d K u₀ M, mul_nonneg hε_nonneg (contractionSigma_nonneg u₀ hg.1.le K)⟩,
      eps_mul_contractionSigma_lt_one h11.five_le_dim
        h11.integrable_kernel h11.memLp_kernel h11.kernel_nontrivial u₀ hg.1 hρ_pos hρ_le
        hε_nonneg hε_le,
      fun v₁ hv₁ v₂ hv₂ ↦
        norm_auxMap_sub_le_of_mem_sobolevBall h11.five_le_dim h11.dim_le_seven
          h11.integrable_kernel h11.memLp_kernel u₀ hρ_le hg hε_nonneg hv₁ hv₂⟩,
    ?_⟩
  obtain ⟨u_p, hu_p_mem, hfix, -, -⟩ := hcontr.exists_fixedPoint' (isComplete_sobolevBall d ρ)
    hmaps (zero_mem_sobolevBall hρ_pos.le) (edist_ne_top 0 (tg 0))
  refine ⟨u_p, ⟨hu_p_mem,
      (auxMap_fixedPt_iff_isPerturbativeSol h11.five_le_dim h11.dim_le_seven
        h11.integrable_kernel h11.memLp_kernel u₀ hρ_le hg ε hu_p_mem).mp hfix⟩,
    ?_⟩
  rintro w ⟨hw_mem, hw_pert⟩
  have hw_fix : Function.IsFixedPt tg w :=
    (auxMap_fixedPt_iff_isPerturbativeSol h11.five_le_dim h11.dim_le_seven
      h11.integrable_kernel h11.memLp_kernel u₀ hρ_le hg ε hw_mem).mpr hw_pert
  have hsub := hcontr.fixedPoint_unique' (x := ⟨w, hw_mem⟩) (y := ⟨u_p, hu_p_mem⟩)
    (Subtype.ext hw_fix) (Subtype.ext hfix)
  exact congrArg Subtype.val hsub

/-- Unique perturbative solution $u_p \in B_\rho$ guaranteed by `Theorem 1.3`. -/
def perturbedSol {d : ℕ}
    {f K : EuclideanSpace ℝ (Fin d) → ℝ}
    (h11 : IsAdmissibleSourceAndKernel d f K)
    {ρ M : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ epsMax d K
      (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) M ρ) :
    SobolevH4 d :=
  (theorem_1_3_existence_unique_perturbedSol h11 hρ_pos hρ_le hg hε_pos hε_le).2.2.choose

/-- `perturbedSol` belongs to $B_\rho$. -/
theorem perturbedSol_mem_sobolevBall {d : ℕ}
    {f K : EuclideanSpace ℝ (Fin d) → ℝ}
    (h11 : IsAdmissibleSourceAndKernel d f K)
    {ρ M : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ epsMax d K
      (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) M ρ) :
    perturbedSol h11 hρ_pos hρ_le hg hε_pos hε_le ∈ sobolevBall d ρ :=
  (theorem_1_3_existence_unique_perturbedSol h11 hρ_pos hρ_le hg hε_pos hε_le).2.2.choose_spec.1.1

/-- `perturbedSol` solves the perturbative equation `(\ref{pert})`. -/
theorem perturbedSol_isPerturbativeSol {d : ℕ}
    {f K : EuclideanSpace ℝ (Fin d) → ℝ}
    (h11 : IsAdmissibleSourceAndKernel d f K)
    {ρ M : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ epsMax d K
      (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) M ρ) :
    IsPerturbativeSol
      (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) K g ε
      (perturbedSol h11 hρ_pos hρ_le hg hε_pos hε_le) :=
  (theorem_1_3_existence_unique_perturbedSol h11 hρ_pos hρ_le hg hε_pos hε_le).2.2.choose_spec.1.2

/-- `perturbedSol` is a fixed point of `auxMap`. -/
theorem auxMap_perturbedSol {d : ℕ}
    {f K : EuclideanSpace ℝ (Fin d) → ℝ}
    (h11 : IsAdmissibleSourceAndKernel d f K)
    {ρ M : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ epsMax d K
      (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) M ρ) :
    auxMap h11.five_le_dim h11.integrable_kernel h11.memLp_kernel
      (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) g ε
      (perturbedSol h11 hρ_pos hρ_le hg hε_pos hε_le) =
    perturbedSol h11 hρ_pos hρ_le hg hε_pos hε_le :=
  (auxMap_fixedPt_iff_isPerturbativeSol h11.five_le_dim h11.dim_le_seven
    h11.integrable_kernel h11.memLp_kernel
    (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) hρ_le hg ε
    (perturbedSol_mem_sobolevBall h11 hρ_pos hρ_le hg hε_pos hε_le)).mpr
    (perturbedSol_isPerturbativeSol h11 hρ_pos hρ_le hg hε_pos hε_le)

/-- Resulting stationary solution $u(x) = u_0(x) + u_p(x)$. -/
@[expose]
def resultingSol {d : ℕ}
    {f K : EuclideanSpace ℝ (Fin d) → ℝ}
    (h11 : IsAdmissibleSourceAndKernel d f K)
    {ρ M : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ epsMax d K
      (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) M ρ) :
    SobolevH4 d :=
  unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source +
    perturbedSol h11 hρ_pos hρ_le hg hε_pos hε_le

/-- Definitional unfolding of `resultingSol`. -/
theorem resultingSol_def {d : ℕ}
    {f K : EuclideanSpace ℝ (Fin d) → ℝ}
    (h11 : IsAdmissibleSourceAndKernel d f K)
    {ρ M : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ epsMax d K
      (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) M ρ) :
    resultingSol h11 hρ_pos hρ_le hg hε_pos hε_le =
      unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source +
        perturbedSol h11 hρ_pos hρ_le hg hε_pos hε_le :=
  rfl

/-- `resultingSol` solves the nonlinear stationary integro-differential equation `(\ref{p})`
(`valnbi.tex:772-774`). -/
theorem resultingSol_isStationarySol {d : ℕ}
    {f K : EuclideanSpace ℝ (Fin d) → ℝ}
    (h11 : IsAdmissibleSourceAndKernel d f K)
    {ρ M : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ epsMax d K
      (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) M ρ) :
    IsStationarySol f K g ε (resultingSol h11 hρ_pos hρ_le hg hε_pos hε_le) :=
  (isStationarySol_add_iff_isPerturbativeSol
    h11.five_le_dim h11.integrable_source h11.memLp_source g ε _).mpr
    (perturbedSol_isPerturbativeSol h11 hρ_pos hρ_le hg hε_pos hε_le)

/-- Nontriviality of the resulting stationary solution (`valnbi.tex:409-411`): since $f$ is
nontrivial and $g(0) = 0$, $u = u_0 + u_p \ne 0$. -/
theorem resultingSol_ne_zero {d : ℕ}
    {f K : EuclideanSpace ℝ (Fin d) → ℝ}
    (h11 : IsAdmissibleSourceAndKernel d f K)
    {ρ M : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ epsMax d K
      (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) M ρ) :
    resultingSol h11 hρ_pos hρ_le hg hε_pos hε_le ≠ 0 := by
  intro h0
  rcases resultingSol_isStationarySol h11 hρ_pos hρ_le hg hε_pos hε_le with
    ⟨hf₂, hconv₂, heq⟩
  have hlhs0 :
      negLaplacianAddBiharmonicCLM d (resultingSol h11 hρ_pos hρ_le hg hε_pos hε_le) = 0 := by
    rw [h0, map_zero]
  rw [hlhs0] at heq
  have hg0 : g 0 = 0 := hg.2.2.1
  have hgy : (fun y ↦ g ((resultingSol h11 hρ_pos hρ_le hg hε_pos hε_le).toLp y)) =ᵐ[volume] 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with y hy
    rw [h0, SobolevH4.toLp_zero, hy, Pi.zero_apply, hg0]
  have hconv_zero :
      convRhs K (fun y ↦ g ((resultingSol h11 hρ_pos hρ_le hg hε_pos hε_le).toLp y)) ε =ᵐ[volume]
        0 := by
    refine .of_forall fun x ↦ ?_
    rw [convRhs_congr_right K hgy ε, convRhs_def, MeasureTheory.convolution_zero,
      Pi.zero_apply, mul_zero]
  have hconv_lp :
      hconv₂.toLp (convRhs K
        (fun y ↦ g ((resultingSol h11 hρ_pos hρ_le hg hε_pos hε_le).toLp y)) ε) = 0 := by
    apply Lp.ext_iff.mpr
    filter_upwards [hconv₂.coeFn_toLp, hconv_zero,
      Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x h1 h2 h3
    rw [h1, h2, h3]
  rw [hconv_lp, add_zero] at heq
  apply h11.source_nontrivial
  filter_upwards [hf₂.coeFn_toLp, Lp.ext_iff.mp heq.symm,
    Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx1 hx2 hx3
  rw [← hx1, hx2, hx3]

/-- Asymptotic decay (`valnbi.tex:770-771`): as $\varepsilon \to 0^+$, the perturbative solution
satisfies $\|u_p\|_{H^4(\mathbb{R}^d)} \to 0$. -/
theorem tendsto_perturbedSol_norm_zero {d : ℕ}
    {f K : EuclideanSpace ℝ (Fin d) → ℝ}
    (h11 : IsAdmissibleSourceAndKernel d f K)
    {ρ M : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity
      (nonlinearityInterval d
        (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source)) M g) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε ∧ ε ≤ epsMax d K
          (unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source) M ρ then
          ‖perturbedSol h11 hρ_pos hρ_le hg hε.1 hε.2‖
        else 0)
      (𝓝[>] 0) (𝓝 0) := by
  let u₀ := unperturbedSol h11.five_le_dim h11.integrable_source h11.memLp_source
  let C : ℝ := M * (‖u₀‖ + 1) ^ 2 * Real.sqrt (selfMapBracket d K u₀)
  have heps_pos : 0 < epsMax d K u₀ M ρ :=
    epsMax_pos h11.five_le_dim h11.integrable_kernel h11.memLp_kernel h11.kernel_nontrivial
      u₀ hg.1 hρ_pos
  have hC_lim : Tendsto (fun ε : ℝ ↦ ε * C) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε * C) (𝓝 0) (𝓝 (0 * C)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    split_ifs with hcond
    · exact norm_nonneg _
    · exact le_rfl
  · filter_upwards [Ioo_mem_nhdsGT heps_pos] with ε hε
    have hcond : 0 < ε ∧ ε ≤ epsMax d K u₀ M ρ := ⟨hε.1, hε.2.le⟩
    split_ifs with hcond'
    · rw [← auxMap_perturbedSol h11 hρ_pos hρ_le hg hcond'.1 hcond'.2]
      have hbound := norm_auxMap_le_of_mem_sobolevBall h11.five_le_dim h11.dim_le_seven
        h11.integrable_kernel h11.memLp_kernel u₀ hρ_le hg hcond'.1.le
        (perturbedSol_mem_sobolevBall h11 hρ_pos hρ_le hg hcond'.1 hcond'.2)
      refine hbound.trans_eq ?_
      dsimp only [C, u₀]
      ring
    · exact False.elim (hcond' hcond)

end TheoremOneThree

end Papers.arxiv_2603_07804
