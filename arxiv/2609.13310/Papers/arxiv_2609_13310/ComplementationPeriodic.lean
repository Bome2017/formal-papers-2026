module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Turner, Francisco Crespo, Nolbert
   Morales, Santiago F. Elena, Josep Sardanyes, "Polymerase-mediated quasispecies dynamics:
   bifurcations, complementation, and robustness of τ-tipping", arXiv:2609.13310 (v1),
   https://arxiv.org/abs/2609.13310. Original paper copyright (c) 2026 Edward A. Turner,
   Francisco Crespo, Nolbert Morales, Santiago F. Elena, Josep Sardanyes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_13310.Defs
public import Papers.arxiv_2609_13310.DelayedInvariance
public import Papers.arxiv_2609_13310.NoPeriodicOrbits
public import Papers.arxiv_2609_13310.ComplementationEquilibria

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Domain Invariance and Periodic-Orbit Exclusion in the Complementation Model

Formalizes boundary inwardness and positive invariance of $\tilde{\mathcal{D}}$, integrating-factor
invariance of the master-free plane $x_0 = 0$, Corollary 1 (non-existence of nonconstant
$T$-periodic orbits in $\tilde{\mathcal{D}}$ when $\tau = 0$ and $\varepsilon_p = \varepsilon$),
and a constant-solution witness clarifying Corollary 1's literal wording under standard Lean axioms,
from Edward A. Turner, Francisco Crespo, Nolbert Morales, Santiago F. Elena, and Josep Sardanyés,
*Polymerase-mediated quasispecies dynamics: bifurcations, complementation, and robustness of
$\tau$-tipping* (`arXiv:2609.13310v1`).

## Main declarations

- `Papers.arxiv_2609_13310.compModelRHS_zero_add_one`,
  `Papers.arxiv_2609_13310.mem_compDomain_of_isCompDDESolution`,
  `Papers.arxiv_2609_13310.mem_compDomain_of_isCompODESolution`: boundary inwardness and
  unconditional positive invariance of $\tilde{\mathcal{D}}$.
- `Papers.arxiv_2609_13310.x0_eq_mul_exp_of_isCompDDESolution`,
  `Papers.arxiv_2609_13310.x0_eq_zero_of_isCompDDESolution`,
  `Papers.arxiv_2609_13310.x0_eq_mul_exp_of_isCompODESolution`,
  `Papers.arxiv_2609_13310.x0_eq_zero_of_isCompODESolution`,
  `Papers.arxiv_2609_13310.compDDESolution_const_history_witness`: integrating-factor
  invariance of the $x_0 = 0$ boundary plane and delayed non-vacuity witness.
- `Papers.arxiv_2609_13310.corollary1_no_nonconstant_periodic_compODESolution`,
  `Papers.arxiv_2609_13310.corollary1_no_nonconstant_periodic_compODESolution_univ`: Corollary 1
  (`Turner_et_al_JMB.tex` L901–903).
- `Papers.arxiv_2609_13310.compEq1_isCompODESolution_periodic`,
  `Papers.arxiv_2609_13310.compEq1_isCompODESolution_periodic_univ`,
  `Papers.arxiv_2609_13310.not_no_periodic_compODESolution_literal`,
  `Papers.arxiv_2609_13310.not_no_periodic_compODESolution_literal_univ`: constant-equilibrium
  witnesses showing Corollary 1 excludes nonconstant $T$-periodic solutions.

## Source correspondence

- Section 3.3 (`\label{sec:complementation}`, `Turner_et_al_JMB.tex` L800–809):
  `mem_compDomain_of_isCompDDESolution`, `mem_compDomain_of_isCompODESolution`,
  `x0_eq_zero_of_isCompDDESolution`, `x0_eq_zero_of_isCompODESolution`.
- Corollary 1 (`Turner_et_al_JMB.tex` L900–903):
  `corollary1_no_nonconstant_periodic_compODESolution`,
  `corollary1_no_nonconstant_periodic_compODESolution_univ`,
  `compEq1_isCompODESolution_periodic`, `compEq1_isCompODESolution_periodic_univ`,
  `not_no_periodic_compODESolution_literal`, `not_no_periodic_compODESolution_literal_univ`.

## Formalization notes

- Corollary 1 (`Turner_et_al_JMB.tex` L901–903, `arXiv:2609.13310v1`): states that system
  `\eqref{eq:DIviruses}` "does not admit any $T$-periodic solution" in $\tilde{\mathcal{D}}$,
  omitting "nonconstant" (cf. L900 "periodic orbits" and Proposition 4 at L517); the constant
  equilibrium trajectory $t \mapsto \mathbf{x}_1^* = (0, 0, 0)$ is trivially $T$-periodic for every
  $T > 0$ (`not_no_periodic_compODESolution_literal`,
  `not_no_periodic_compODESolution_literal_univ`).
-/

public section

namespace Papers.arxiv_2609_13310

/-! ### Boundary inwardness and positive invariance of $\tilde{\mathcal{D}}$ -/

/-- Sum of the genome equations $dx_0/dt + dx_1/dt$ for `compModelRHS`. -/
theorem compModelRHS_zero_add_one (r₀ μ γ k₀ ε εₚ : ℝ) (x : Fin 3 → ℝ) (p_lag : ℝ) :
    compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 0 + compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 1 =
      r₀ * p_lag * (γ * x 0 + (1 - γ) * x 1) * (1 - x 0 - x 1) - ε * (x 0 + x 1) := by
  simp only [compModelRHS_zero, compModelRHS_one]; ring

/-- On the boundary face $x_0 = 0$, the master genome component of `compModelRHS` vanishes. -/
theorem compModelRHS_zero_of_x0_eq_zero (r₀ μ γ k₀ ε εₚ : ℝ) {x : Fin 3 → ℝ}
    (hx0 : x 0 = 0) (p_lag : ℝ) : compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 0 = 0 := by
  simp [hx0]

/-- On the boundary face $x_1 = 0$ inside $\tilde{\mathcal{D}}$, the mutant genome component of
`compModelRHS` is nonnegative when $r_0, \mu, \gamma, p_{\mathrm{lag}} \ge 0$. -/
theorem compModelRHS_one_nonneg_of_x1_eq_zero {r₀ μ γ k₀ ε εₚ : ℝ}
    (hr₀ : 0 ≤ r₀) (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) {x : Fin 3 → ℝ} (hxD : x ∈ compDomain)
    (hx1 : x 1 = 0) {p_lag : ℝ} (hp : 0 ≤ p_lag) :
    0 ≤ compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 1 := by
  rw [mem_compDomain_iff] at hxD
  simp only [compModelRHS_one, hx1, mul_zero, add_zero, sub_zero]
  have h1 : 0 ≤ x 0 := hxD.1
  have h2 : 0 ≤ 1 - x 0 := by linarith [hxD.2.2.2.2]
  positivity

/-- On the boundary face $p = 0$ inside $\tilde{\mathcal{D}}$, the polymerase component of
`compModelRHS` is nonnegative when $k_0 \ge 0$. -/
theorem compModelRHS_two_nonneg_of_x2_eq_zero {r₀ μ γ k₀ ε εₚ : ℝ} (hk₀ : 0 ≤ k₀)
    {x : Fin 3 → ℝ} (hxD : x ∈ compDomain) (hx2 : x 2 = 0) (p_lag : ℝ) :
    0 ≤ compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 2 := by
  rw [mem_compDomain_iff] at hxD
  simp only [compModelRHS_two, hx2, sub_zero, mul_zero, mul_one]
  exact mul_nonneg hk₀ hxD.1

/-- On the boundary face $x_0 + x_1 = 1$, the sum of genome derivatives equals $-\varepsilon$. -/
theorem compModelRHS_zero_add_one_of_sum_eq_one (r₀ μ γ k₀ ε εₚ : ℝ) {x : Fin 3 → ℝ}
    (hsum : x 0 + x 1 = 1) (p_lag : ℝ) :
    compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 0 + compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 1 = -ε := by
  rw [compModelRHS_zero_add_one, show 1 - x 0 - x 1 = 0 by linarith, hsum]; ring

/-- On the boundary face $x_0 + x_1 = 1$, the sum of genome derivatives is strictly negative
whenever $\varepsilon > 0$. -/
theorem compModelRHS_zero_add_one_neg_of_sum_eq_one (r₀ μ γ k₀ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (εₚ : ℝ) {x : Fin 3 → ℝ} (hsum : x 0 + x 1 = 1) (p_lag : ℝ) :
    compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 0 + compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 1 < 0 := by
  rw [compModelRHS_zero_add_one_of_sum_eq_one r₀ μ γ k₀ ε εₚ hsum p_lag]; linarith

/-- On the boundary face $p = 1$, the polymerase derivative equals $-\varepsilon_p$. -/
theorem compModelRHS_two_of_p_eq_one (r₀ μ γ k₀ ε εₚ : ℝ) {x : Fin 3 → ℝ}
    (hp : x 2 = 1) (p_lag : ℝ) : compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 2 = -εₚ := by
  simp [compModelRHS_two, hp]

/-- On the boundary face $p = 1$, the polymerase derivative is strictly negative whenever
$\varepsilon_p > 0$. -/
theorem compModelRHS_two_neg_of_p_eq_one (r₀ μ γ k₀ ε : ℝ) {εₚ : ℝ} (hεp : 0 < εₚ)
    {x : Fin 3 → ℝ} (hp : x 2 = 1) (p_lag : ℝ) :
    compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 2 < 0 := by
  rw [compModelRHS_two_of_p_eq_one r₀ μ γ k₀ ε εₚ hp p_lag]; linarith

/-- Unconditional positive invariance of $\tilde{\mathcal{D}}$ for solutions of the
three-variable delayed complementation system with initial history in $\tilde{\mathcal{D}}$. -/
theorem mem_compDomain_of_isCompDDESolution
    {r₀ μ γ k₀ ε εₚ τ : ℝ} (hτ : 0 ≤ τ) (hr₀ : 0 ≤ r₀) (hk₀ : 0 ≤ k₀) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {x : ℝ → Fin 3 → ℝ} (hx_hist : ∀ ξ ∈ Set.Icc (-τ) 0, x ξ ∈ compDomain)
    (hx_sol : IsCompDDESolution r₀ μ γ k₀ ε εₚ τ x (Set.Ici 0)) :
    ∀ t ≥ 0, x t ∈ compDomain := by
  have hmax : max τ 0 = τ := max_eq_left hτ
  have hmem := mem_fullDomain_of_isFullDDESolution hτ le_rfl hr₀ zero_le_one hk₀ le_rfl
    hμ0 hμ1 hγ0 hγ1 hε hεp (x := fun t ↦ embedCompToFull (x t))
    (fun ξ hξ ↦ (embedCompToFull_mem_fullDomain_iff _).mpr (hx_hist ξ (by rwa [hmax] at hξ)))
    ((isCompDDESolution_iff_embedCompToFull r₀ 1 μ γ k₀ ε εₚ τ 0 x (Set.Ici 0)).mp hx_sol)
  exact fun t ht ↦ (embedCompToFull_mem_fullDomain_iff (x t)).mp (hmem t ht)

/-- Unconditional positive invariance of $\tilde{\mathcal{D}}$ for solutions of the
non-delayed three-variable complementation ODE system starting in $\tilde{\mathcal{D}}$. -/
theorem mem_compDomain_of_isCompODESolution
    {r₀ μ γ k₀ ε εₚ : ℝ} (hr₀ : 0 ≤ r₀) (hk₀ : 0 ≤ k₀) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ) {x : ℝ → Fin 3 → ℝ}
    (hx0 : x 0 ∈ compDomain) (hx_sol : IsCompODESolution r₀ μ γ k₀ ε εₚ x (Set.Ici 0)) :
    ∀ t ≥ 0, x t ∈ compDomain :=
  fun t ht ↦ (embedCompToFull_mem_fullDomain_iff (x t)).mp <|
    mem_fullDomain_of_isFullODESolution hr₀ zero_le_one hk₀ le_rfl hμ0 hμ1 hγ0 hγ1 hε hεp
      ((embedCompToFull_mem_fullDomain_iff (x 0)).mpr hx0)
      ((isCompODESolution_iff_embedCompToFull r₀ 1 μ γ k₀ ε εₚ x (Set.Ici 0)).mp hx_sol) t ht

/-! ### Integrating-factor invariance of the $x_0 = 0$ plane -/

private lemma eq_mul_exp_integral_of_linear_ode
    {f a : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf_cont : ContinuousOn f (Set.Icc u v)) (ha_cont : ContinuousOn a (Set.Icc u v))
    (hderiv : ∀ s ∈ Set.Ioo u v, HasDerivAt f (a s * f s) s) :
    f v = f u * Real.exp (∫ s in u..v, a s) := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-∫ y in u..s, a y) * f s
  have hI_cont : ContinuousOn (fun s ↦ ∫ y in u..s, a y) (Set.Icc u v) := by
    have h : ContinuousOn (fun s ↦ ∫ y in u..s, a y) (Set.uIcc u v) :=
      intervalIntegral.continuousOn_primitive_interval'
        (ha_cont.intervalIntegrable_of_Icc huv) Set.left_mem_uIcc
    rwa [Set.uIcc_of_le huv] at h
  have hψ_cont : ContinuousOn ψ (Set.Icc u v) := fun s hs ↦
    ((Real.continuous_exp.comp continuous_neg).continuousAt.continuousWithinAt.comp
      (hI_cont s hs) (Set.mapsTo_univ _ _)).mul (hf_cont s hs)
  have hψ_deriv : ∀ s ∈ Set.Ioo u v, HasDerivAt ψ 0 s := fun s hs ↦ by
    have hI_int : IntervalIntegrable a MeasureTheory.volume u s :=
      (ha_cont.mono (Set.Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have hmeas : StronglyMeasurableAtFilter a (nhds s) MeasureTheory.volume :=
      (ha_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hI_deriv := intervalIntegral.integral_hasDerivAt_right hI_int hmeas
      (ha_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    convert hI_deriv.fun_neg.exp.mul (hderiv s hs) using 1; ring
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hψ_cont hψ_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hzero
  have hψv : Real.exp (-∫ y in u..v, a y) * f v = f u := by
    have hψu : ψ u = f u := by simp [ψ]
    have hsub : ψ v = ψ u := by linarith
    simpa [ψ, hψu] using hsub
  calc f v = (Real.exp (∫ y in u..v, a y) * Real.exp (-∫ y in u..v, a y)) * f v := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (∫ y in u..v, a y) * (Real.exp (-∫ y in u..v, a y) * f v) := by ring
    _ = f u * Real.exp (∫ s in u..v, a s) := by rw [hψv]; ring

/-- Integrating-factor identity for $x_0(t)$ along solutions of the delayed complementation
system with continuous initial history on $[-\tau, 0]$. -/
theorem x0_eq_mul_exp_of_isCompDDESolution
    {r₀ μ γ k₀ ε εₚ τ : ℝ} (hτ : 0 ≤ τ) (φ : C(Set.Icc (-τ) 0, Fin 3 → ℝ))
    {x : ℝ → Fin 3 → ℝ} (hx_hist : ∀ ξ : Set.Icc (-τ) 0, x ξ.1 = φ ξ)
    (hx_sol : IsCompDDESolution r₀ μ γ k₀ ε εₚ τ x (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    x t 0 = x 0 0 * Real.exp
      (∫ s in (0 : ℝ)..t, (r₀ * x (s - τ) 2 * (1 - μ) * γ * (1 - x s 0 - x s 1) - ε)) := by
  have hx_cont : ContinuousOn x (Set.Ici (-τ)) := by
    have h_union : Set.Icc (-τ) 0 ∪ Set.Ici 0 = Set.Ici (-τ) := by
      ext s; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
      exact ⟨by rintro (⟨h1, _⟩ | h2); exacts [h1, by linarith],
        fun hs ↦ (le_total s 0).imp (fun hs0 ↦ ⟨hs, hs0⟩) id⟩
    have hcont_hist : ContinuousOn x (Set.Icc (-τ) 0) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : (Set.Icc (-τ) 0).domRestrict x = φ := by
        ext ξ i; exact congrArg (fun z : Fin 3 → ℝ ↦ z i) (hx_hist ξ)
      rw [hfun]; exact φ.continuous
    have hcont_zero : ContinuousOn x (Set.Ici 0) := continuousOn_pi.mpr fun i s hs ↦
      ((isCompDDESolution_def _ _ _ _ _ _ _ _ _).mp hx_sol s hs i).continuousWithinAt
    rw [← h_union]
    exact hcont_hist.union_of_isClosed hcont_zero isClosed_Icc isClosed_Ici
  have hcoord : ∀ i (f : ℝ → ℝ), ContinuousOn f (Set.Icc 0 t) →
      (∀ s ∈ Set.Icc 0 t, -τ ≤ f s) → ContinuousOn (fun s ↦ x (f s) i) (Set.Icc 0 t) :=
    fun i f hf hmem ↦ (continuousOn_pi.mp hx_cont i).comp hf hmem
  have hx0c : ContinuousOn (fun s ↦ x s 0) (Set.Icc 0 t) :=
    hcoord 0 id continuousOn_id fun s hs ↦ le_trans (neg_nonpos.mpr hτ) hs.1
  have hx1c : ContinuousOn (fun s ↦ x s 1) (Set.Icc 0 t) :=
    hcoord 1 id continuousOn_id fun s hs ↦ le_trans (neg_nonpos.mpr hτ) hs.1
  have hp_c := hcoord 2 (fun s ↦ s - τ) (continuous_id.sub continuous_const).continuousOn
    fun _ hs ↦ by linarith [hs.1]
  have ha_cont : ContinuousOn
      (fun s ↦ r₀ * x (s - τ) 2 * (1 - μ) * γ * (1 - x s 0 - x s 1) - ε) (Set.Icc 0 t) :=
    fun s hs ↦ (((((continuousWithinAt_const.mul (hp_c s hs)).mul
      continuousWithinAt_const).mul continuousWithinAt_const).mul
      ((continuousWithinAt_const.sub (hx0c s hs)).sub (hx1c s hs))).sub
      continuousWithinAt_const)
  refine eq_mul_exp_integral_of_linear_ode ht hx0c ha_cont fun s hs ↦ ?_
  exact (((isCompDDESolution_def _ _ _ _ _ _ _ _ _).mp hx_sol s hs.1.le 0).hasDerivAt
    (Ici_mem_nhds hs.1)).congr_deriv (by simp only [compModelRHS_zero]; ring)

/-- Forward invariance of the boundary plane $x_0 = 0$ along solutions of the delayed
complementation system with continuous initial history. -/
theorem x0_eq_zero_of_isCompDDESolution
    {r₀ μ γ k₀ ε εₚ τ : ℝ} (hτ : 0 ≤ τ) (φ : C(Set.Icc (-τ) 0, Fin 3 → ℝ))
    {x : ℝ → Fin 3 → ℝ} (hx_hist : ∀ ξ : Set.Icc (-τ) 0, x ξ.1 = φ ξ) (hx0 : x 0 0 = 0)
    (hx_sol : IsCompDDESolution r₀ μ γ k₀ ε εₚ τ x (Set.Ici 0)) : ∀ t ≥ 0, x t 0 = 0 :=
  fun t ht ↦ by
    rw [x0_eq_mul_exp_of_isCompDDESolution hτ φ hx_hist hx_sol ht, hx0, zero_mul]

/-- Two-sided integrating-factor formula for $x_0(t)$ along non-delayed complementation ODE
trajectories on any convex time interval containing $0$. -/
theorem x0_eq_mul_exp_of_isCompODESolution
    {r₀ μ γ k₀ ε εₚ : ℝ} {x : ℝ → Fin 3 → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (hx_sol : IsCompODESolution r₀ μ γ k₀ ε εₚ x S) {t : ℝ} (ht : t ∈ S) :
    x t 0 = x 0 0 * Real.exp
      (∫ s in (0 : ℝ)..t, (r₀ * x s 2 * (1 - μ) * γ * (1 - x s 0 - x s 1) - ε)) := by
  have hx_cont : ContinuousOn x S := continuousOn_pi.mpr fun i s hs ↦
    ((isCompODESolution_def _ _ _ _ _ _ _ _).mp hx_sol s hs i).continuousWithinAt
  let a : ℝ → ℝ := fun s ↦ r₀ * x s 2 * (1 - μ) * γ * (1 - x s 0 - x s 1) - ε
  have ha_cont_S : ContinuousOn a S := fun s hs ↦
    (((((continuousWithinAt_const.mul ((continuousOn_pi.mp hx_cont 2) s hs)).mul
      continuousWithinAt_const).mul continuousWithinAt_const).mul
      ((continuousWithinAt_const.sub ((continuousOn_pi.mp hx_cont 0) s hs)).sub
        ((continuousOn_pi.mp hx_cont 1) s hs))).sub continuousWithinAt_const)
  have hderiv : ∀ s ∈ S, HasDerivWithinAt (fun u ↦ x u 0) (a s * x s 0) S s := fun s hs ↦ by
    convert (isCompODESolution_def _ _ _ _ _ _ _ _).mp hx_sol s hs 0 using 1
    simp only [compVectorField_zero, a]; ring
  rcases le_total 0 t with ht0 | ht0
  · have hIcc : Set.Icc 0 t ⊆ S := hS.ordConnected.out h0 ht
    exact eq_mul_exp_integral_of_linear_ode ht0 ((continuousOn_pi.mp hx_cont 0).mono hIcc)
      (ha_cont_S.mono hIcc) fun s hs ↦ (hderiv s (hIcc ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (Set.Ioo_subset_Icc_self.trans hIcc))
  · have hIcc : Set.Icc t 0 ⊆ S := hS.ordConnected.out ht h0
    have hback := eq_mul_exp_integral_of_linear_ode ht0 ((continuousOn_pi.mp hx_cont 0).mono hIcc)
      (ha_cont_S.mono hIcc) fun s hs ↦ (hderiv s (hIcc ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (Set.Ioo_subset_Icc_self.trans hIcc))
    calc x t 0
        = (Real.exp (-∫ s in t..0, a s) * Real.exp (∫ s in t..0, a s)) * x t 0 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-∫ s in t..0, a s) * (x t 0 * Real.exp (∫ s in t..0, a s)) := by ring
      _ = Real.exp (-∫ s in t..0, a s) * x 0 0 := by rw [← hback]
      _ = x 0 0 * Real.exp (∫ s in (0 : ℝ)..t, a s) := by
          rw [intervalIntegral.integral_symm, neg_neg, mul_comm]

/-- Two-sided invariance of the boundary plane $x_0 = 0$ along non-delayed complementation ODE
trajectories on any convex time interval containing $0$. -/
theorem x0_eq_zero_of_isCompODESolution
    {r₀ μ γ k₀ ε εₚ : ℝ} {x : ℝ → Fin 3 → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S) (hx0 : x 0 0 = 0)
    (hx_sol : IsCompODESolution r₀ μ γ k₀ ε εₚ x S) : ∀ t ∈ S, x t 0 = 0 := fun t ht ↦ by
  rw [x0_eq_mul_exp_of_isCompODESolution hS h0 hx_sol ht, hx0, zero_mul]

/-- Non-vacuity witness for `mem_compDomain_of_isCompDDESolution` and
`x0_eq_zero_of_isCompDDESolution`: for any delay $\tau \ge 0$ and $0 < p_0 \le 1$, the constant
non-equilibrium initial history $(0, 0, p_0) \in \tilde{\mathcal{D}}$ extends to a non-constant
delayed complementation solution on $[0, \infty)$. -/
theorem compDDESolution_const_history_witness
    {r₀ μ γ k₀ ε εₚ τ p₀ : ℝ} (hτ : 0 ≤ τ) (hr₀ : 0 ≤ r₀) (hk₀ : 0 ≤ k₀) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    (hp₀_pos : 0 < p₀) (hp₀_le : p₀ ≤ 1) :
    let x : ℝ → Fin 3 → ℝ :=
      fun t ↦ mkState3 0 0 (if t ≤ 0 then p₀ else p₀ * Real.exp (-εₚ * t))
    let φ : C(Set.Icc (-τ) 0, Fin 3 → ℝ) := ContinuousMap.const _ (mkState3 0 0 p₀)
    (∀ ξ ∈ Set.Icc (-τ) 0, x ξ ∈ compDomain) ∧
      compVectorField r₀ μ γ k₀ ε εₚ (mkState3 0 0 p₀) ≠ 0 ∧
      (∀ ξ : Set.Icc (-τ) 0, x ξ.1 = φ ξ) ∧
      IsCompDDESolution r₀ μ γ k₀ ε εₚ τ x (Set.Ici 0) ∧
      (∀ t > 0, x t ≠ x 0) ∧
      (∀ t ≥ 0, x t ∈ compDomain) ∧
      (∀ t ≥ 0, x t 0 = 0) := by
  intro x φ
  have hhist : ∀ ξ ∈ Set.Icc (-τ) 0, x ξ ∈ compDomain := fun ξ hξ ↦
    (mkState3_mem_compDomain_iff 0 0 p₀).mpr
      ⟨le_rfl, le_rfl, hp₀_pos.le, hp₀_le, by norm_num⟩ |> fun hm ↦ by simpa [x, hξ.2] using hm
  have hne : compVectorField r₀ μ γ k₀ ε εₚ (mkState3 0 0 p₀) ≠ 0 := by
    intro h0; have h2 := congrFun h0 2
    simp only [compVectorField_two, mkState3_zero, mkState3_two, mul_zero, Pi.zero_apply] at h2
    linarith [mul_pos hεp hp₀_pos]
  have hφ_eq : ∀ ξ : Set.Icc (-τ) 0, x ξ.1 = φ ξ := fun ξ ↦ by simp [x, φ, ξ.2.2]
  have hsol : IsCompDDESolution r₀ μ γ k₀ ε εₚ τ x (Set.Ici 0) :=
    (isCompDDESolution_def _ _ _ _ _ _ _ _ _).mpr fun t ht i ↦ by
      have h_eqon : Set.EqOn (fun s ↦ x s 2) (fun s ↦ p₀ * Real.exp (-εₚ * s)) (Set.Ici 0) :=
        fun s hs ↦ by
          rcases eq_or_lt_of_le hs with rfl | hs_pos
          · simp [x]
          · simp [x, not_le_of_gt hs_pos]
      fin_cases i <;> dsimp only
      · simpa [x, ht] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      · simpa [x, ht] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      · simp only [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
        have hexp : HasDerivAt (fun s ↦ p₀ * Real.exp (-εₚ * s))
            (-εₚ * (p₀ * Real.exp (-εₚ * t))) t := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            (((hasDerivAt_id t).const_mul (-εₚ)).exp).const_mul p₀
        have heq2 : -εₚ * (p₀ * Real.exp (-εₚ * t)) =
            compModelRHS r₀ μ γ k₀ ε εₚ (x t) (x (t - τ) 2) 2 := by
          simp only [compModelRHS_two, show x t 0 = 0 from by simp [x]]
          rw [show x t 2 = p₀ * Real.exp (-εₚ * t) from h_eqon ht]; ring
        rw [← heq2]
        exact (hexp.hasDerivWithinAt).congr h_eqon (h_eqon ht)
  have hnc : ∀ t > 0, x t ≠ x 0 := fun t ht heq ↦ by
    have h2 := congrFun heq 2
    simp only [x, mkState3_two, le_refl, ↓reduceIte, not_le_of_gt ht] at h2
    have hlt : Real.exp (-εₚ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    nlinarith [mul_lt_mul_of_pos_left hlt hp₀_pos]
  exact ⟨hhist, hne, hφ_eq, hsol, hnc,
    mem_compDomain_of_isCompDDESolution hτ hr₀ hk₀ hμ0 hμ1 hγ0 hγ1 hε hεp hhist hsol,
    x0_eq_zero_of_isCompDDESolution hτ φ hφ_eq (by simp [x]) hsol⟩

/-! ### Corollary 1: non-existence of nonconstant periodic orbits when $\tau = 0$ -/

/-- **Corollary 1** (`Turner_et_al_JMB.tex` L901–903): for $\tau = 0$, $\varepsilon_p =
\varepsilon$, $0 < \mu, \gamma < 1$, and $r_0, k_0, \varepsilon, T > 0$, any $T$-periodic
solution of the three-variable complementation ODE on $[0, \infty)$ with initial condition in
$\tilde{\mathcal{D}}$ is constant. -/
theorem corollary1_no_nonconstant_periodic_compODESolution {r₀ μ γ k₀ ε T : ℝ}
    (hr₀ : 0 < r₀) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hk₀ : 0 < k₀) (hε : 0 < ε) (hT : 0 < T) {x : ℝ → Fin 3 → ℝ}
    (hx_per : Function.Periodic x T) (hx_sol : IsCompODESolution r₀ μ γ k₀ ε ε x (Set.Ici 0))
    (hx0 : x 0 ∈ compDomain) : ∀ t, x t = x 0 := fun t ↦
  embedCompToFull_injective <|
    no_nonconstant_periodic_fullODESolution_of_k1_nonneg_of_mem_init
      hr₀ one_pos hμ₀ hμ₁ hγ₀ hγ₁ hk₀ le_rfl hε hT
      (fun s ↦ congrArg embedCompToFull (hx_per s))
      ((isCompODESolution_iff_embedCompToFull r₀ 1 μ γ k₀ ε ε x (Set.Ici 0)).mp hx_sol)
      ((embedCompToFull_mem_fullDomain_iff (x 0)).mpr hx0) t

/-- Variant of Corollary 1 assuming a global solution on $\mathbb{R}$ contained in
$\tilde{\mathcal{D}}$. -/
theorem corollary1_no_nonconstant_periodic_compODESolution_univ {r₀ μ γ k₀ ε T : ℝ}
    (hr₀ : 0 < r₀) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hk₀ : 0 < k₀) (hε : 0 < ε) (hT : 0 < T) {x : ℝ → Fin 3 → ℝ}
    (hx_per : Function.Periodic x T) (hx_sol : IsCompODESolution r₀ μ γ k₀ ε ε x Set.univ)
    (hx_dom : ∀ t, x t ∈ compDomain) : ∀ t, x t = x 0 := fun t ↦
  embedCompToFull_injective <|
    no_nonconstant_periodic_fullODESolution_of_k1_nonneg
      hr₀ one_pos hμ₀ hμ₁ hγ₀ hγ₁ hk₀ le_rfl hε hT
      (fun s ↦ congrArg embedCompToFull (hx_per s))
      ((isCompODESolution_iff_embedCompToFull r₀ 1 μ γ k₀ ε ε x Set.univ).mp hx_sol)
      (fun s ↦ (embedCompToFull_mem_fullDomain_iff (x s)).mpr (hx_dom s)) t

/-- Constant equilibrium witness on $\mathbb{R}$: the extinction equilibrium
$\mathbf{x}_1^* = (0, 0, 0) \in \tilde{\mathcal{D}}$ defines a $T$-periodic solution of the
complementation ODE on `Set.univ` for every $T > 0$ and all parameter values. -/
theorem compEq1_isCompODESolution_periodic_univ (r₀ μ γ k₀ ε εₚ T : ℝ) :
    Function.Periodic (fun _ : ℝ ↦ compEq1) T ∧
      IsCompODESolution r₀ μ γ k₀ ε εₚ (fun _ : ℝ ↦ compEq1) Set.univ ∧
      compEq1 ∈ compDomain :=
  ⟨fun _ ↦ rfl, (isCompODESolution_def _ _ _ _ _ _ _ _).mpr fun t _ i ↦ by
    have hc : compVectorField r₀ μ γ k₀ ε εₚ compEq1 i = 0 :=
      congrFun (compVectorField_compEq1_eq_zero r₀ μ γ k₀ ε εₚ) i
    rw [hc]; exact hasDerivWithinAt_const t Set.univ _,
   compEq1_mem_compDomain⟩

/-- Constant equilibrium witness on $[0, \infty)$: the extinction equilibrium
$\mathbf{x}_1^* = (0, 0, 0) \in \tilde{\mathcal{D}}$ defines a $T$-periodic solution of the
complementation ODE on `Set.Ici 0` for every $T > 0$ and all parameter values. -/
theorem compEq1_isCompODESolution_periodic (r₀ μ γ k₀ ε εₚ T : ℝ) :
    Function.Periodic (fun _ : ℝ ↦ compEq1) T ∧
      IsCompODESolution r₀ μ γ k₀ ε εₚ (fun _ : ℝ ↦ compEq1) (Set.Ici 0) ∧
      compEq1 ∈ compDomain :=
  let ⟨hper, hsol, hdom⟩ := compEq1_isCompODESolution_periodic_univ r₀ μ γ k₀ ε εₚ T
  ⟨hper, (isCompODESolution_def _ _ _ _ _ _ _ _).mpr fun t _ i ↦
    ((isCompODESolution_def _ _ _ _ _ _ _ _).mp hsol t trivial i).mono (Set.subset_univ _), hdom⟩

/-- Refutation of the literal wording of Corollary 1 without the qualifier "nonconstant" on
$[0, \infty)$: for all parameters and every $T > 0$, a constant $T$-periodic solution in
$\tilde{\mathcal{D}}$ exists (namely $t \mapsto \mathbf{x}_1^*$). -/
theorem not_no_periodic_compODESolution_literal (r₀ μ γ k₀ ε εₚ T : ℝ) :
    ¬ (∀ x : ℝ → Fin 3 → ℝ, Function.Periodic x T →
      IsCompODESolution r₀ μ γ k₀ ε εₚ x (Set.Ici 0) → x 0 ∈ compDomain → False) := by
  intro h
  rcases compEq1_isCompODESolution_periodic r₀ μ γ k₀ ε εₚ T with ⟨hper, hsol, hdom⟩
  exact h (fun _ ↦ compEq1) hper hsol hdom

/-- Refutation of the literal wording of Corollary 1 without the qualifier "nonconstant" on
$\mathbb{R}$ (`Set.univ`): for all parameters and every $T > 0$, a constant $T$-periodic solution
contained in $\tilde{\mathcal{D}}$ exists (namely $t \mapsto \mathbf{x}_1^*$). -/
theorem not_no_periodic_compODESolution_literal_univ (r₀ μ γ k₀ ε εₚ T : ℝ) :
    ¬ (∀ x : ℝ → Fin 3 → ℝ, Function.Periodic x T →
      IsCompODESolution r₀ μ γ k₀ ε εₚ x Set.univ → (∀ t, x t ∈ compDomain) → False) := by
  intro h
  rcases compEq1_isCompODESolution_periodic_univ r₀ μ γ k₀ ε εₚ T with ⟨hper, hsol, hdom⟩
  exact h (fun _ ↦ compEq1) hper hsol fun _ ↦ hdom

end Papers.arxiv_2609_13310

end
