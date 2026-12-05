module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Guevara, Marco Zenari, Giorgio
   Nicoletti, Elisa Marini, Samir Suweis, Sandro Azaele, Marco Formentin, "Pulse
   desynchronization of neural populations by targeting the centroid of the limit cycle in phase
   space", arXiv:2603.12878 (v1), https://arxiv.org/abs/2603.12878v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
public import TauCeti.Analysis.Convex.FiniteMean
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coupled FitzHugh–Nagumo Population Model and Pulse Control

This module formalizes Sections 2.1 and 2.2 of Guevara, Zenari, Nicoletti, Marini, Suweis, Azaele,
and Formentin, *Pulse desynchronization of neural populations by targeting the centroid of the
limit cycle in phase space* (`arXiv:2603.12878v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_12878.FitzHughNagumoParams`, `benchmarkParams`: parameter tuple
  $(\xi, \delta, \nu, \varepsilon, \alpha, \beta, \gamma, \mu, \sigma)$ and the benchmark
  parameter regime.
* `Papers.arxiv_2603_12878.meanField`: ensemble average $N^{-1} \sum_{j=1}^N x_j$, linked to
  `TauCeti.finiteMean`.
* `Papers.arxiv_2603_12878.particleDriftXRaw`, `particleDriftX`, `particleDriftY`,
  `IsParticleSolution`, `isParticleSolution_iff_integral`, `hasDerivAt_meanFieldX`,
  `hasDerivAt_meanFieldY`: the coupled $N$-oscillator FitzHugh–Nagumo ODE system, its Volterra
  integral equivalence on $[0, T]$, and the exact ensemble-mean evolution equations.
* `Papers.arxiv_2603_12878.xNullcline`, `yNullcline`, `IsEquilibrium`, `exists_equilibrium`,
  `meanFieldJacobianTrace`, `meanFieldJacobianDet`, `benchmark_equilibrium_unstable`: nullcline
  geometry, existence of a real equilibrium via the intermediate value theorem, and linear
  instability ($\mathrm{tr}\,J > 0$, $\det J > 0$) across the benchmark coupling regime
  $\varepsilon \in [0, 0.45]$.
* `Papers.arxiv_2603_12878.applyPulse`, `empiricalVariance`, `empiricalVariance_applyPulse`,
  `applyPulse_targets_point`: rigid phase-space pulse control shifting the ensemble mean to any
  desired target while preserving centered coordinates and empirical variance.

## Source correspondence

* Section 2.1, Eq. (1): `FitzHughNagumoParams`, `benchmarkParams`, `meanField`, `particleDriftXRaw`,
  `particleDriftX`, `particleDriftY`, `IsParticleSolution`, `hasDerivAt_meanFieldX`,
  `hasDerivAt_meanFieldY`, `xNullcline`, `yNullcline`, `IsEquilibrium`,
  `benchmark_equilibrium_unstable`.
* Section 2.2: `applyPulse`, `empiricalVariance`, `meanField_applyPulse_fst`,
  `meanField_applyPulse_snd`, `centered_applyPulse_fst`, `centered_applyPulse_snd`,
  `empiricalVariance_applyPulse`, `applyPulse_targets_point`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_12878

/-! ### Parameters and Benchmark Regime -/

/-- Parameters $(\xi, \delta, \nu, \varepsilon, \alpha, \beta, \gamma, \mu, \sigma)$ for the
mean-field coupled FitzHugh–Nagumo neural population model. -/
@[ext]
structure FitzHughNagumoParams where
  /-- Linear feedback coefficient $\xi$ in the fast $x$-equation. -/
  ξ : ℝ
  /-- Cubic nonlinearity coefficient $\delta$ in the fast $x$-equation. -/
  δ : ℝ
  /-- Recovery coupling coefficient $\nu$ in the fast $x$-equation. -/
  ν : ℝ
  /-- Global mean-field coupling strength $\varepsilon \ge 0$. -/
  ε : ℝ
  /-- Time-scale separation parameter $\alpha$ in the slow $y$-equation. -/
  α : ℝ
  /-- Linear damping coefficient $\beta$ in the slow $y$-equation. -/
  β : ℝ
  /-- Constant offset $\gamma$ in the slow $y$-equation. -/
  γ : ℝ
  /-- Mean $\mu$ of the external input currents. -/
  μ : ℝ
  /-- Standard deviation $\sigma$ of the external input currents. -/
  σ : ℝ

/-- Benchmark parameter choice from Section 2.1 with coupling strength $\varepsilon$:
$\xi = 1$, $\delta = -1/3$, $\nu = -1$, $\alpha = 0.1$, $\beta = -0.8$, $\gamma = 0.7$,
$\mu = 0.6$, and $\sigma = 0.1$ ($\sigma^2 = 0.01$). -/
noncomputable def benchmarkParams (ε : ℝ) : FitzHughNagumoParams :=
  ⟨1, -1 / 3, -1, ε, 0.1, -0.8, 0.7, 0.6, 0.1⟩

@[simp] theorem benchmarkParams_ξ (ε : ℝ) : (benchmarkParams ε).ξ = 1 := rfl
@[simp] theorem benchmarkParams_δ (ε : ℝ) : (benchmarkParams ε).δ = -1 / 3 := rfl
@[simp] theorem benchmarkParams_ν (ε : ℝ) : (benchmarkParams ε).ν = -1 := rfl
@[simp] theorem benchmarkParams_ε (ε : ℝ) : (benchmarkParams ε).ε = ε := rfl
@[simp] theorem benchmarkParams_α (ε : ℝ) : (benchmarkParams ε).α = 0.1 := rfl
@[simp] theorem benchmarkParams_β (ε : ℝ) : (benchmarkParams ε).β = -0.8 := rfl
@[simp] theorem benchmarkParams_γ (ε : ℝ) : (benchmarkParams ε).γ = 0.7 := rfl
@[simp] theorem benchmarkParams_μ (ε : ℝ) : (benchmarkParams ε).μ = 0.6 := rfl
@[simp] theorem benchmarkParams_σ (ε : ℝ) : (benchmarkParams ε).σ = 0.1 := rfl

/-- The benchmark parameter set has strictly negative cubic coefficient $\delta = -1/3 < 0$. -/
theorem benchmarkParams_delta_neg (ε : ℝ) : (benchmarkParams ε).δ < 0 := by
  norm_num [benchmarkParams]

/-! ### Population Mean Fields -/

/-- Ensemble average $N^{-1} \sum_{j=1}^N x_j$ of a population vector `x : Fin N → ℝ`. -/
noncomputable def meanField (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, x j

/-- Unfolding equation for `meanField`. -/
theorem meanField_def (N : ℕ) (x : Fin N → ℝ) :
    meanField N x = (N : ℝ)⁻¹ * ∑ j : Fin N, x j := rfl

/-- For `N = 0`, `meanField 0 x` equals `0`. -/
@[simp]
theorem meanField_zero (x : Fin 0 → ℝ) : meanField 0 x = 0 := by
  simp [meanField]

/-- Equality of `meanField N x` with `TauCeti.finiteMean ℝ x`. -/
theorem meanField_eq_finiteMean (N : ℕ) (x : Fin N → ℝ) :
    meanField N x = TauCeti.finiteMean ℝ x := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, meanField_def]

/-- The empirical mean of a constant vector `fun _ ↦ c` of length `N ≠ 0` equals `c`. -/
theorem meanField_const {N : ℕ} (hN : N ≠ 0) (c : ℝ) :
    meanField N (fun _ ↦ c) = c := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp [meanField, hN']

/-- Linearity of `meanField` under pointwise addition. -/
theorem meanField_add (N : ℕ) (x y : Fin N → ℝ) :
    meanField N (fun i ↦ x i + y i) = meanField N x + meanField N y := by
  simp only [meanField, Finset.sum_add_distrib, mul_add]

/-- Linearity of `meanField` under pointwise subtraction. -/
theorem meanField_sub (N : ℕ) (x y : Fin N → ℝ) :
    meanField N (fun i ↦ x i - y i) = meanField N x - meanField N y := by
  simp only [meanField, Finset.sum_sub_distrib, mul_sub]

/-- Homogeneity of `meanField` under scalar multiplication. -/
theorem meanField_smul (N : ℕ) (c : ℝ) (x : Fin N → ℝ) :
    meanField N (fun i ↦ c * x i) = c * meanField N x := by
  simp only [meanField, ← Finset.mul_sum, mul_left_comm]

/-- Linearity of `meanField` under pointwise negation. -/
theorem meanField_neg (N : ℕ) (x : Fin N → ℝ) :
    meanField N (fun i ↦ -x i) = -meanField N x := by
  simp only [meanField, Finset.sum_neg_distrib, mul_neg]

/-- Deviations `x j - meanField N x` sum to zero for `N ≠ 0`. -/
theorem meanField_sum_sub_eq_zero {N : ℕ} (hN : N ≠ 0) (x : Fin N → ℝ) :
    ∑ j : Fin N, (x j - meanField N x) = 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp [meanField, Finset.sum_sub_distrib, hN']

/-! ### Coupled $N$-Oscillator FitzHugh–Nagumo System -/

/-- Drift of the fast variable $x_i$ in terms of raw input currents $I_{\mathrm{raw}, i}$. -/
noncomputable def particleDriftXRaw (P : FitzHughNagumoParams) (N : ℕ) (Iraw : Fin N → ℝ)
    (x y : Fin N → ℝ) (i : Fin N) : ℝ :=
  P.ξ * x i + P.δ * x i ^ 3 + P.ν * y i + P.ε * meanField N x + Iraw i

/-- Drift of the fast variable $x_i$ with standardized input currents $I_i$
($I_{\mathrm{raw}, i} = \mu + \sigma I_i$). -/
noncomputable def particleDriftX (P : FitzHughNagumoParams) (N : ℕ) (I : Fin N → ℝ)
    (x y : Fin N → ℝ) (i : Fin N) : ℝ :=
  P.ξ * x i + P.δ * x i ^ 3 + P.ν * y i + P.ε * meanField N x + P.μ + P.σ * I i

/-- Drift of the slow recovery variable $y_i$. -/
def particleDriftY (P : FitzHughNagumoParams) {N : ℕ} (x y : Fin N → ℝ) (i : Fin N) : ℝ :=
  P.α * (x i + P.β * y i + P.γ)

/-- Unfolding equation for `particleDriftXRaw`. -/
theorem particleDriftXRaw_def (P : FitzHughNagumoParams) (N : ℕ) (Iraw : Fin N → ℝ)
    (x y : Fin N → ℝ) (i : Fin N) :
    particleDriftXRaw P N Iraw x y i =
      P.ξ * x i + P.δ * x i ^ 3 + P.ν * y i + P.ε * meanField N x + Iraw i := rfl

/-- Unfolding equation for `particleDriftX`. -/
theorem particleDriftX_def (P : FitzHughNagumoParams) (N : ℕ) (I : Fin N → ℝ)
    (x y : Fin N → ℝ) (i : Fin N) :
    particleDriftX P N I x y i =
      P.ξ * x i + P.δ * x i ^ 3 + P.ν * y i + P.ε * meanField N x + P.μ + P.σ * I i := rfl

/-- Unfolding equation for `particleDriftY`. -/
theorem particleDriftY_def (P : FitzHughNagumoParams) {N : ℕ} (x y : Fin N → ℝ) (i : Fin N) :
    particleDriftY P x y i = P.α * (x i + P.β * y i + P.γ) := rfl

/-- Equivalence between raw-current and standardized-current fast drift when
$I_{\mathrm{raw}, i} = \mu + \sigma I_i$. -/
theorem particleDriftXRaw_eq_particleDriftX (P : FitzHughNagumoParams) (N : ℕ)
    (Iraw I : Fin N → ℝ) (hI : ∀ i, Iraw i = P.μ + P.σ * I i)
    (x y : Fin N → ℝ) (i : Fin N) :
    particleDriftXRaw P N Iraw x y i = particleDriftX P N I x y i := by
  simp only [particleDriftXRaw, particleDriftX, hI i]
  ring

/-- Classical solution predicate for the coupled $N$-oscillator FitzHugh–Nagumo system on `s`. -/
def IsParticleSolution (P : FitzHughNagumoParams) (N : ℕ) (I : Fin N → ℝ)
    (x y : Fin N → ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ i : Fin N,
    HasDerivAt (x i) (particleDriftX P N I (fun j ↦ x j t) (fun j ↦ y j t) i) t ∧
    HasDerivAt (y i) (particleDriftY P (fun j ↦ x j t) (fun j ↦ y j t) i) t

/-- Unfolding characterization of `IsParticleSolution`. -/
theorem isParticleSolution_def (P : FitzHughNagumoParams) (N : ℕ) (I : Fin N → ℝ)
    (x y : Fin N → ℝ → ℝ) (s : Set ℝ) :
    IsParticleSolution P N I x y s ↔
      ∀ t ∈ s, ∀ i : Fin N,
        HasDerivAt (x i) (particleDriftX P N I (fun j ↦ x j t) (fun j ↦ y j t) i) t ∧
        HasDerivAt (y i) (particleDriftY P (fun j ↦ x j t) (fun j ↦ y j t) i) t :=
  Iff.rfl

/-- Restriction of a particle solution to any subset `s₁ ⊆ s₂`. -/
theorem isParticleSolution_mono {P : FitzHughNagumoParams} {N : ℕ} {I : Fin N → ℝ}
    {x y : Fin N → ℝ → ℝ} {s₁ s₂ : Set ℝ} (hs : s₁ ⊆ s₂)
    (h : IsParticleSolution P N I x y s₂) :
    IsParticleSolution P N I x y s₁ :=
  fun t ht ↦ h t (hs ht)

private theorem continuousOn_finset_sum' {ι : Type*} (t : Finset ι) {f : ι → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuousOn_meanField {N : ℕ} {x : Fin N → ℝ → ℝ} {s : Set ℝ}
    (hx : ∀ j, ContinuousOn (x j) s) :
    ContinuousOn (fun t ↦ meanField N (fun j ↦ x j t)) s := by
  simp only [meanField]
  exact continuousOn_const.mul (continuousOn_finset_sum' _ fun j _ ↦ hx j)

private theorem continuousOn_particleDriftX (P : FitzHughNagumoParams) (N : ℕ) (I : Fin N → ℝ)
    {x y : Fin N → ℝ → ℝ} {s : Set ℝ}
    (hx : ∀ j, ContinuousOn (x j) s) (hy : ∀ j, ContinuousOn (y j) s) (i : Fin N) :
    ContinuousOn (fun t ↦ particleDriftX P N I (fun j ↦ x j t) (fun j ↦ y j t) i) s := by
  simp only [particleDriftX]
  refine (((((continuousOn_const.mul (hx i)).add (continuousOn_const.mul ((hx i).pow 3))).add
    (continuousOn_const.mul (hy i))).add
    (continuousOn_const.mul (continuousOn_meanField hx))).add
    continuousOn_const).add continuousOn_const

private theorem continuousOn_particleDriftY (P : FitzHughNagumoParams) {N : ℕ}
    {x y : Fin N → ℝ → ℝ} {s : Set ℝ}
    (hx : ∀ j, ContinuousOn (x j) s) (hy : ∀ j, ContinuousOn (y j) s) (i : Fin N) :
    ContinuousOn (fun t ↦ particleDriftY P (fun j ↦ x j t) (fun j ↦ y j t) i) s := by
  simp only [particleDriftY]
  exact continuousOn_const.mul
    (((hx i).add (continuousOn_const.mul (hy i))).add continuousOn_const)

private theorem integral_eq_add_of_hasDerivAt {f f' : ℝ → ℝ} {T t : ℝ}
    (ht : t ∈ Icc 0 T) (hcont : ContinuousOn f (Icc 0 T))
    (hderiv : ∀ τ ∈ Ioo 0 T, HasDerivAt f (f' τ) τ)
    (hf' : ContinuousOn f' (Icc 0 T)) :
    f t = f 0 + ∫ s in (0 : ℝ)..t, f' s := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Set.Icc_subset_Icc le_rfl ht.2
  have hint : IntervalIntegrable f' volume 0 t := (hf'.mono hsub).intervalIntegrable_of_Icc ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hcont.mono hsub) (fun τ hτ ↦ hderiv τ (Set.Ioo_subset_Ioo le_rfl ht.2 hτ)) hint
  linarith

private theorem hasDerivAt_of_integral_eq {f f' : ℝ → ℝ} {T t : ℝ}
    (ht : t ∈ Ioo 0 T) (hf' : ContinuousOn f' (Icc 0 T))
    (hint : ∀ τ ∈ Icc 0 T, f τ = f 0 + ∫ s in (0 : ℝ)..τ, f' s) :
    HasDerivAt f (f' t) t := by
  have hint_t : IntervalIntegrable f' volume 0 t :=
    (hf'.mono (Set.Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hf'_Ioo : ContinuousOn f' (Ioo 0 T) := hf'.mono Set.Ioo_subset_Icc_self
  have hcontAt : ContinuousAt f' t := (hf'_Ioo t ht).continuousAt (Ioo_mem_nhds ht.1 ht.2)
  have hmeas : StronglyMeasurableAtFilter f' (𝓝 t) volume :=
    hf'_Ioo.stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hderiv : HasDerivAt (fun τ ↦ f 0 + ∫ s in (0 : ℝ)..τ, f' s) (0 + f' t) t :=
    (hasDerivAt_const t (f 0)).add
      (intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcontAt)
  rw [zero_add] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
  exact hint τ (Set.Ioo_subset_Icc_self hτ)

/-- Equivalence on $[0, T]$ between continuous trajectories satisfying the FitzHugh–Nagumo ODE
on $(0, T)$ and solutions of the corresponding Volterra integral equations on $[0, T]$. -/
theorem isParticleSolution_iff_integral (P : FitzHughNagumoParams) (N : ℕ) (I : Fin N → ℝ)
    (x y : Fin N → ℝ → ℝ) (T : ℝ) :
    ((∀ i, ContinuousOn (x i) (Icc 0 T)) ∧ (∀ i, ContinuousOn (y i) (Icc 0 T)) ∧
      IsParticleSolution P N I x y (Ioo 0 T)) ↔
    ((∀ i, ContinuousOn (x i) (Icc 0 T)) ∧ (∀ i, ContinuousOn (y i) (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, ∀ i : Fin N,
        x i t = x i 0 + ∫ s in (0 : ℝ)..t,
          particleDriftX P N I (fun j ↦ x j s) (fun j ↦ y j s) i ∧
        y i t = y i 0 + ∫ s in (0 : ℝ)..t,
          particleDriftY P (fun j ↦ x j s) (fun j ↦ y j s) i) := by
  constructor
  · rintro ⟨hx, hy, hsol⟩
    refine ⟨hx, hy, fun t ht i ↦ ⟨?_, ?_⟩⟩
    · exact integral_eq_add_of_hasDerivAt ht (hx i) (fun τ hτ ↦ (hsol τ hτ i).1)
        (continuousOn_particleDriftX P N I hx hy i)
    · exact integral_eq_add_of_hasDerivAt ht (hy i) (fun τ hτ ↦ (hsol τ hτ i).2)
        (continuousOn_particleDriftY P hx hy i)
  · rintro ⟨hx, hy, hint⟩
    refine ⟨hx, hy, fun t ht i ↦ ⟨?_, ?_⟩⟩
    · exact hasDerivAt_of_integral_eq ht (continuousOn_particleDriftX P N I hx hy i)
        fun τ hτ ↦ (hint τ hτ i).1
    · exact hasDerivAt_of_integral_eq ht (continuousOn_particleDriftY P hx hy i)
        fun τ hτ ↦ (hint τ hτ i).2

/-- Time derivative of the ensemble mean $X(t) = N^{-1} \sum_{i=1}^N x_i(t)$ along a particle
solution on `s`. -/
theorem hasDerivAt_meanFieldX (P : FitzHughNagumoParams) (N : ℕ) [NeZero N]
    (I : Fin N → ℝ) (x y : Fin N → ℝ → ℝ) (s : Set ℝ)
    (hsol : IsParticleSolution P N I x y s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ meanField N (fun i ↦ x i τ))
      ((P.ξ + P.ε) * meanField N (fun i ↦ x i t) +
        P.δ * meanField N (fun i ↦ x i t ^ 3) +
        P.ν * meanField N (fun i ↦ y i t) + P.μ + P.σ * meanField N I) t := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin N, x i τ)
      (∑ i : Fin N, particleDriftX P N I (fun j ↦ x j t) (fun j ↦ y j t) i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hsol t ht i).1
  have hmul := hsum.const_mul (N : ℝ)⁻¹
  have heq : (P.ξ + P.ε) * meanField N (fun i ↦ x i t) +
      P.δ * meanField N (fun i ↦ x i t ^ 3) +
      P.ν * meanField N (fun i ↦ y i t) + P.μ + P.σ * meanField N I =
      (N : ℝ)⁻¹ * ∑ i : Fin N, particleDriftX P N I (fun j ↦ x j t) (fun j ↦ y j t) i := by
    simp only [particleDriftX, meanField, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
    ring
  rw [heq]
  exact hmul

/-- Time derivative of the ensemble mean $Y(t) = N^{-1} \sum_{i=1}^N y_i(t)$ along a particle
solution on `s`. -/
theorem hasDerivAt_meanFieldY (P : FitzHughNagumoParams) (N : ℕ) [NeZero N]
    (I : Fin N → ℝ) (x y : Fin N → ℝ → ℝ) (s : Set ℝ)
    (hsol : IsParticleSolution P N I x y s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ meanField N (fun i ↦ y i τ))
      (P.α * (meanField N (fun i ↦ x i t) +
        P.β * meanField N (fun i ↦ y i t) + P.γ)) t := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin N, y i τ)
      (∑ i : Fin N, particleDriftY P (fun j ↦ x j t) (fun j ↦ y j t) i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hsol t ht i).2
  have hmul := hsum.const_mul (N : ℝ)⁻¹
  have heq : P.α * (meanField N (fun i ↦ x i t) + P.β * meanField N (fun i ↦ y i t) + P.γ) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, particleDriftY P (fun j ↦ x j t) (fun j ↦ y j t) i := by
    simp only [particleDriftY, meanField, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
  rw [heq]
  exact hmul

/-- On the synchronous manifold $x_i(t) = X(t)$ for all $i$, the empirical third moment
$N^{-1} \sum_{i=1}^N x_i(t)^3$ equals $X(t)^3$. -/
theorem meanField_cube_eq_cube_of_sync {N : ℕ} (hN : N ≠ 0) (x : Fin N → ℝ → ℝ)
    (X : ℝ → ℝ) (t : ℝ) (hsync : ∀ i : Fin N, x i t = X t) :
    meanField N (fun i ↦ x i t ^ 3) = X t ^ 3 := by
  simp only [hsync]
  exact meanField_const hN (X t ^ 3)

/-! ### Nullclines and Unstable Equilibrium Point -/

/-- Mean-field $x$-nullcline $(\xi + \varepsilon) x + \delta x^3 + \nu y + \mu = 0$. -/
def xNullcline (P : FitzHughNagumoParams) (x y : ℝ) : Prop :=
  (P.ξ + P.ε) * x + P.δ * x ^ 3 + P.ν * y + P.μ = 0

/-- Mean-field $y$-nullcline $\alpha (x + \beta y + \gamma) = 0$. -/
def yNullcline (P : FitzHughNagumoParams) (x y : ℝ) : Prop :=
  P.α * (x + P.β * y + P.γ) = 0

/-- Equilibrium point $(x, y)$ of the mean-field FitzHugh–Nagumo system. -/
def IsEquilibrium (P : FitzHughNagumoParams) (x y : ℝ) : Prop :=
  xNullcline P x y ∧ yNullcline P x y

/-- Unfolding characterization of `xNullcline`. -/
theorem xNullcline_def (P : FitzHughNagumoParams) (x y : ℝ) :
    xNullcline P x y ↔ (P.ξ + P.ε) * x + P.δ * x ^ 3 + P.ν * y + P.μ = 0 := Iff.rfl

/-- Unfolding characterization of `yNullcline`. -/
theorem yNullcline_def (P : FitzHughNagumoParams) (x y : ℝ) :
    yNullcline P x y ↔ P.α * (x + P.β * y + P.γ) = 0 := Iff.rfl

/-- Unfolding characterization of `IsEquilibrium`. -/
theorem isEquilibrium_def (P : FitzHughNagumoParams) (x y : ℝ) :
    IsEquilibrium P x y ↔ xNullcline P x y ∧ yNullcline P x y := Iff.rfl

/-- Explicit graph representation $y = -((\xi + \varepsilon) x + \delta x^3 + \mu)/\nu$ of the
$x$-nullcline when $\nu \neq 0$. -/
theorem xNullcline_iff_eq (P : FitzHughNagumoParams) (hν : P.ν ≠ 0) (x y : ℝ) :
    xNullcline P x y ↔ y = -((P.ξ + P.ε) * x + P.δ * x ^ 3 + P.μ) / P.ν := by
  rw [xNullcline_def]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Explicit linear graph $y = -(x + \gamma)/\beta$ of the $y$-nullcline when $\alpha \neq 0$
and $\beta \neq 0$. -/
theorem yNullcline_iff_eq (P : FitzHughNagumoParams) (hα : P.α ≠ 0) (hβ : P.β ≠ 0) (x y : ℝ) :
    yNullcline P x y ↔ y = -(x + P.γ) / P.β := by
  rw [yNullcline_def, mul_eq_zero, or_iff_right hα]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Reduction of the equilibrium system `IsEquilibrium P x y` to a depressed-type cubic equation in
$x$ together with $y = -(x + \gamma)/\beta$ when $\alpha \neq 0$ and $\beta \neq 0$. -/
theorem isEquilibrium_iff_cubic (P : FitzHughNagumoParams)
    (hα : P.α ≠ 0) (hβ : P.β ≠ 0) (x y : ℝ) :
    IsEquilibrium P x y ↔
      (P.β * P.δ * x ^ 3 + (P.β * (P.ξ + P.ε) - P.ν) * x + (P.β * P.μ - P.ν * P.γ) = 0 ∧
        y = -(x + P.γ) / P.β) := by
  rw [isEquilibrium_def, yNullcline_iff_eq P hα hβ]
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨?_, rfl⟩
    rw [xNullcline_def] at hx
    have hmul := congrArg (fun z ↦ P.β * z) hx
    field_simp at hmul
    linarith
  · rintro ⟨hcubic, rfl⟩
    refine ⟨?_, rfl⟩
    rw [xNullcline_def]
    have hdiv := congrArg (fun z ↦ z / P.β) hcubic
    field_simp at hdiv ⊢
    linarith

private theorem cubic_real_root (c₃ c₁ c₀ : ℝ) (hc₃ : c₃ ≠ 0) :
    ∃ x : ℝ, c₃ * x ^ 3 + c₁ * x + c₀ = 0 := by
  let g : ℝ → ℝ := fun x ↦ c₃ * x ^ 3 + c₁ * x + c₀
  have hg_cont : Continuous g :=
    ((continuous_const.mul (continuous_pow 3)).add (continuous_const.mul continuous_id)).add
      continuous_const
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max 1 ((|c₁| + |c₀| + 1) / |c₃|) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hR ▸ le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hc₃_abs : 0 < |c₃| := abs_pos.mpr hc₃
  have hR_bound : |c₁| + |c₀| + 1 ≤ |c₃| * R := by
    rw [mul_comm]
    exact (div_le_iff₀ hc₃_abs).mp (hR ▸ le_max_right _ _)
  have hdom : |c₁| * R + |c₀| < |c₃| * R ^ 3 := by
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith
    have h0 : |c₀| ≤ |c₀| * R := le_mul_of_one_le_right (abs_nonneg c₀) hR1
    have h2 : (|c₁| + |c₀|) * R < (|c₁| + |c₀| + 1) * R := by nlinarith
    have h3 : (|c₁| + |c₀| + 1) * R ≤ |c₃| * R ^ 3 := by
      calc (|c₁| + |c₀| + 1) * R ≤ (|c₃| * R) * R := mul_le_mul_of_nonneg_right hR_bound hR0.le
        _ = |c₃| * R ^ 2 := by ring
        _ ≤ |c₃| * R ^ 3 := mul_le_mul_of_nonneg_left hR3 hc₃_abs.le
    linarith
  have hneg_le : -R ≤ R := by linarith
  have hc₁_pos : -c₁ * R ≤ |c₁| * R := mul_le_mul_of_nonneg_right (neg_le_abs c₁) hR0.le
  have hc₁_neg : c₁ * R ≤ |c₁| * R := mul_le_mul_of_nonneg_right (le_abs_self c₁) hR0.le
  have hc₀_pos : -c₀ ≤ |c₀| := neg_le_abs c₀
  have hc₀_neg : c₀ ≤ |c₀| := le_abs_self c₀
  rcases lt_or_gt_of_ne hc₃ with hc₃_neg | hc₃_pos
  · have habs : -c₃ = |c₃| := (abs_of_neg hc₃_neg).symm
    have hleft : 0 < g (-R) := by
      have hlead : c₃ * (-R) ^ 3 = |c₃| * R ^ 3 := by rw [← habs]; ring
      dsimp only [g]
      linarith
    have hright : g R < 0 := by
      have hlead : c₃ * R ^ 3 = -(|c₃| * R ^ 3) := by rw [← habs]; ring
      dsimp only [g]
      linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hneg_le hg_cont.continuousOn ⟨hright.le, hleft.le⟩
    exact ⟨x, hx⟩
  · have habs : c₃ = |c₃| := (abs_of_pos hc₃_pos).symm
    have hleft : g (-R) < 0 := by
      have hlead : c₃ * (-R) ^ 3 = -(|c₃| * R ^ 3) := by rw [← habs]; ring
      dsimp only [g]
      linarith
    have hright : 0 < g R := by
      have hlead : c₃ * R ^ 3 = |c₃| * R ^ 3 := by rw [← habs]
      dsimp only [g]
      linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hneg_le hg_cont.continuousOn ⟨hleft.le, hright.le⟩
    exact ⟨x, hx⟩

/-- Existence of at least one steady-state equilibrium $(x, y)$ whenever $\delta \neq 0$,
$\alpha \neq 0$, and $\beta \neq 0$. -/
theorem exists_equilibrium (P : FitzHughNagumoParams)
    (hδ : P.δ ≠ 0) (hα : P.α ≠ 0) (hβ : P.β ≠ 0) :
    ∃ x y : ℝ, IsEquilibrium P x y := by
  obtain ⟨x, hx⟩ := cubic_real_root (P.β * P.δ) (P.β * (P.ξ + P.ε) - P.ν)
    (P.β * P.μ - P.ν * P.γ) (mul_ne_zero hβ hδ)
  exact ⟨x, -(x + P.γ) / P.β, (isEquilibrium_iff_cubic P hα hβ x _).mpr ⟨hx, rfl⟩⟩

/-- Trace of the Jacobian of the 2D mean-field FitzHugh–Nagumo system at $(x, y)$. -/
def meanFieldJacobianTrace (P : FitzHughNagumoParams) (x : ℝ) : ℝ :=
  P.ξ + P.ε + 3 * P.δ * x ^ 2 + P.α * P.β

/-- Determinant of the Jacobian of the 2D mean-field FitzHugh–Nagumo system at $(x, y)$. -/
def meanFieldJacobianDet (P : FitzHughNagumoParams) (x : ℝ) : ℝ :=
  P.α * (P.β * (P.ξ + P.ε + 3 * P.δ * x ^ 2) - P.ν)

/-- Unfolding equation for `meanFieldJacobianTrace`. -/
theorem meanFieldJacobianTrace_def (P : FitzHughNagumoParams) (x : ℝ) :
    meanFieldJacobianTrace P x = P.ξ + P.ε + 3 * P.δ * x ^ 2 + P.α * P.β := rfl

/-- Unfolding equation for `meanFieldJacobianDet`. -/
theorem meanFieldJacobianDet_def (P : FitzHughNagumoParams) (x : ℝ) :
    meanFieldJacobianDet P x = P.α * (P.β * (P.ξ + P.ε + 3 * P.δ * x ^ 2) - P.ν) := rfl

private theorem benchmark_cubic_lower_bound {ε x : ℝ} (hε0 : 0 ≤ ε)
    (hcubic : x ^ 3 - 3 * (ε - 1 / 4) * x + 33 / 40 = 0) :
    -(18 / 25 + ε) < x := by
  by_contra hle
  push Not at hle
  obtain ⟨u, hu⟩ : ∃ u, u = 18 / 25 + ε := ⟨_, rfl⟩
  have hu1 : 18 / 25 ≤ u := by linarith
  have hxu : x ≤ -u := by linarith
  have hquad : 0 < u ^ 2 - 3 * (ε - 1 / 4) := by nlinarith [sq_nonneg (u - 3 / 2)]
  have hx2 : u ^ 2 ≤ x ^ 2 := by nlinarith
  have hprod1 : x * (x ^ 2 - 3 * (ε - 1 / 4)) ≤ x * (u ^ 2 - 3 * (ε - 1 / 4)) :=
    mul_le_mul_of_nonpos_left (by linarith) (by linarith)
  have hprod2 : x * (u ^ 2 - 3 * (ε - 1 / 4)) ≤ (-u) * (u ^ 2 - 3 * (ε - 1 / 4)) :=
    mul_le_mul_of_nonneg_right hxu hquad.le
  have hp : (-u) * (u ^ 2 - 3 * (ε - 1 / 4)) + 33 / 40 < 0 := by
    have hεu : ε = u - 18 / 25 := by linarith
    rw [hεu]
    obtain ⟨t, ht⟩ : ∃ t, t = u - 1 := ⟨_, rfl⟩
    have hut : u = 1 + t := by linarith
    rw [hut]
    rcases le_total t 0 with ht0 | ht0
    · have hfact : (7 / 25 : ℝ) ^ 3 - (-t) ^ 3 =
          (t + 7 / 25) * ((7 / 25) ^ 2 + (7 / 25) * (-t) + (-t) ^ 2) := by ring
      have hpos : 0 ≤ (7 / 25 : ℝ) ^ 2 + (7 / 25) * (-t) + (-t) ^ 2 := by nlinarith
      have hmul := mul_nonneg (by linarith : 0 ≤ t + 7 / 25) hpos
      linarith
    · have ht3 : 0 ≤ (t - 1 / 5) ^ 2 * (t + 2 / 5) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
  have hcub_eq : x ^ 3 - 3 * (ε - 1 / 4) * x + 33 / 40 =
      x * (x ^ 2 - 3 * (ε - 1 / 4)) + 33 / 40 := by ring
  linarith

private theorem benchmark_cubic_115_bound {ε x : ℝ} (hε1 : ε ≤ 0.45)
    (hcubic : x ^ 3 - 3 * (ε - 1 / 4) * x + 33 / 40 = 0) :
    -1.15 < x := by
  by_contra hle
  push Not at hle
  have hx2 : 529 / 400 ≤ x ^ 2 := by nlinarith
  have hquad : 289 / 400 ≤ x ^ 2 - 3 * (ε - 1 / 4) := by linarith
  have hprod : x * (x ^ 2 - 3 * (ε - 1 / 4)) ≤ -(23 / 20) * (289 / 400) := by nlinarith
  have hcub_eq : x ^ 3 - 3 * (ε - 1 / 4) * x + 33 / 40 =
      x * (x ^ 2 - 3 * (ε - 1 / 4)) + 33 / 40 := by ring
  linarith

private theorem benchmark_cubic_upper_bound {ε x : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 0.45)
    (hcubic : x ^ 3 - 3 * (ε - 1 / 4) * x + 33 / 40 = 0) :
    x < -0.6 := by
  by_contra hge
  push Not at hge
  rcases le_total x 0 with hx0 | hx0
  · have hfact : x ^ 3 + 27 / 125 = (x + 3 / 5) * (x ^ 2 - 3 / 5 * x + 9 / 25) := by ring
    have hpos : 0 ≤ x ^ 2 - 3 / 5 * x + 9 / 25 := by nlinarith [sq_nonneg x]
    have hx3 : -(27 / 125) ≤ x ^ 3 := by
      have hmul := mul_nonneg (by linarith : 0 ≤ x + 3 / 5) hpos
      linarith
    rcases le_total ε (1 / 4) with hε_le | hε_ge
    · have hlin : -(9 / 20) ≤ 3 * (1 / 4 - ε) * x := by nlinarith
      linarith
    · have hlin : 0 ≤ -3 * (ε - 1 / 4) * x := by nlinarith
      linarith
  · have hcube_tan : 0 ≤ (x - 9 / 20) ^ 2 * (x + 9 / 10) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have hlin : 0 ≤ (243 / 400 - 3 * (ε - 1 / 4)) * x := by nlinarith
    linarith

/-- Localization and linear instability of the mean-field equilibrium in the benchmark regime
across coupling strengths $\varepsilon \in [0, 0.45]$: $-1.15 < x < -0.6$, $\mathrm{tr}\,J(x) > 0$,
and $\det J(x) > 0$. -/
theorem benchmark_equilibrium_unstable (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 0.45)
    {x y : ℝ} (heq : IsEquilibrium (benchmarkParams ε) x y) :
    -1.15 < x ∧ x < -0.6 ∧
      0 < meanFieldJacobianTrace (benchmarkParams ε) x ∧
      0 < meanFieldJacobianDet (benchmarkParams ε) x := by
  have hα : (benchmarkParams ε).α ≠ 0 := by norm_num
  have hβ : (benchmarkParams ε).β ≠ 0 := by norm_num
  obtain ⟨hcub, _⟩ := (isEquilibrium_iff_cubic (benchmarkParams ε) hα hβ x y).mp heq
  simp only [benchmarkParams_β, benchmarkParams_δ, benchmarkParams_ξ, benchmarkParams_ε,
    benchmarkParams_ν, benchmarkParams_μ, benchmarkParams_γ] at hcub
  have hcubic : x ^ 3 - 3 * (ε - 1 / 4) * x + 33 / 40 = 0 := by linarith
  have hlow := benchmark_cubic_lower_bound hε0 hcubic
  have hx115 := benchmark_cubic_115_bound hε1 hcubic
  have hhigh := benchmark_cubic_upper_bound hε0 hε1 hcubic
  have hx2_ub : x ^ 2 < (18 / 25 + ε) ^ 2 := by nlinarith
  have hx2_lb : 0.36 < x ^ 2 := by nlinarith
  refine ⟨hx115, hhigh, ?_, ?_⟩
  · simp only [meanFieldJacobianTrace, benchmarkParams_ξ, benchmarkParams_ε,
      benchmarkParams_δ, benchmarkParams_α, benchmarkParams_β]
    nlinarith
  · simp only [meanFieldJacobianDet, benchmarkParams_α, benchmarkParams_β,
      benchmarkParams_ξ, benchmarkParams_ε, benchmarkParams_δ, benchmarkParams_ν]
    nlinarith

/-! ### Feedback Signal and Pulse-Control Strategy -/

/-- Instantaneous population pulse of intensity $(A, B)$ shifting $x_i \mapsto x_i + A$ and
$y_i \mapsto y_i + B$ uniformly across all oscillators $i \in \{1, \dots, N\}$. -/
def applyPulse {N : ℕ} (A B : ℝ) (x y : Fin N → ℝ) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (fun i ↦ x i + A, fun i ↦ y i + B)

/-- First coordinate projection of `applyPulse`. -/
@[simp]
theorem applyPulse_fst {N : ℕ} (A B : ℝ) (x y : Fin N → ℝ) :
    (applyPulse A B x y).1 = fun i ↦ x i + A := rfl

/-- Second coordinate projection of `applyPulse`. -/
@[simp]
theorem applyPulse_snd {N : ℕ} (A B : ℝ) (x y : Fin N → ℝ) :
    (applyPulse A B x y).2 = fun i ↦ y i + B := rfl

/-- Empirical phase-space variance $N^{-1} \sum_{i=1}^N \big((x_i - X)^2 + (y_i - Y)^2\big)$
measuring population dispersion around the ensemble mean $(X, Y)$. -/
noncomputable def empiricalVariance (N : ℕ) (x y : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ((x i - meanField N x) ^ 2 + (y i - meanField N y) ^ 2)

/-- Unfolding equation for `empiricalVariance`. -/
theorem empiricalVariance_def (N : ℕ) (x y : Fin N → ℝ) :
    empiricalVariance N x y =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ((x i - meanField N x) ^ 2 + (y i - meanField N y) ^ 2) := rfl

/-- Nonnegativity of `empiricalVariance`. -/
theorem empiricalVariance_nonneg (N : ℕ) (x y : Fin N → ℝ) :
    0 ≤ empiricalVariance N x y := by
  rw [empiricalVariance_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
  exact Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Effect of a uniform pulse `(A, B)` on the ensemble mean `X` when `N ≠ 0`. -/
theorem meanField_applyPulse_fst {N : ℕ} (hN : N ≠ 0) (A B : ℝ) (x y : Fin N → ℝ) :
    meanField N (applyPulse A B x y).1 = meanField N x + A := by
  rw [applyPulse_fst, meanField_add, meanField_const hN]

/-- Effect of a uniform pulse `(A, B)` on the ensemble mean `Y` when `N ≠ 0`. -/
theorem meanField_applyPulse_snd {N : ℕ} (hN : N ≠ 0) (A B : ℝ) (x y : Fin N → ℝ) :
    meanField N (applyPulse A B x y).2 = meanField N y + B := by
  rw [applyPulse_snd, meanField_add, meanField_const hN]

/-- Centered `x`-coordinates `x i - meanField N x` are invariant under any uniform pulse `(A, B)`
when `N ≠ 0`. -/
theorem centered_applyPulse_fst {N : ℕ} (hN : N ≠ 0) (A B : ℝ) (x y : Fin N → ℝ) (i : Fin N) :
    (applyPulse A B x y).1 i - meanField N (applyPulse A B x y).1 = x i - meanField N x := by
  rw [meanField_applyPulse_fst hN, applyPulse_fst]
  ring

/-- Centered `y`-coordinates `y i - meanField N y` are invariant under any uniform pulse `(A, B)`
when `N ≠ 0`. -/
theorem centered_applyPulse_snd {N : ℕ} (hN : N ≠ 0) (A B : ℝ) (x y : Fin N → ℝ) (i : Fin N) :
    (applyPulse A B x y).2 i - meanField N (applyPulse A B x y).2 = y i - meanField N y := by
  rw [meanField_applyPulse_snd hN, applyPulse_snd]
  ring

/-- Empirical phase-space variance is invariant under any uniform pulse `(A, B)` when `N ≠ 0`. -/
theorem empiricalVariance_applyPulse {N : ℕ} (hN : N ≠ 0) (A B : ℝ) (x y : Fin N → ℝ) :
    empiricalVariance N (applyPulse A B x y).1 (applyPulse A B x y).2 =
      empiricalVariance N x y := by
  simp only [empiricalVariance, centered_applyPulse_fst hN, centered_applyPulse_snd hN]

/-- Applying the feedback pulse `(xc - X, yc - Y)` translates the ensemble mean `(X, Y)` exactly
to `(xc, yc)` while preserving the population empirical variance. -/
theorem applyPulse_targets_point {N : ℕ} (hN : N ≠ 0) (x y : Fin N → ℝ) (xc yc : ℝ) :
    meanField N (applyPulse (xc - meanField N x) (yc - meanField N y) x y).1 = xc ∧
    meanField N (applyPulse (xc - meanField N x) (yc - meanField N y) x y).2 = yc ∧
    empiricalVariance N (applyPulse (xc - meanField N x) (yc - meanField N y) x y).1
      (applyPulse (xc - meanField N x) (yc - meanField N y) x y).2 =
      empiricalVariance N x y := by
  refine ⟨?_, ?_, empiricalVariance_applyPulse hN _ _ x y⟩
  · rw [meanField_applyPulse_fst hN]
    ring
  · rw [meanField_applyPulse_snd hN]
    ring

end Papers.arxiv_2603_12878
